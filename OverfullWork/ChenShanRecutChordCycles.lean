module

public import OverfullWork.ChenShanBipartiteChordAssembly
public import OverfullWork.ChenShanChordAndReplacementReserves
public import OverfullWork.ChenShanChordOrdinaryIntervals
public import OverfullWork.ChenShanMarkedCycleReplacement

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion InducedDigraphSampling DirectedRegularPairs
open scoped Classical

universe u

private theorem chord_rotate_cast {n m : ℕ} (h : n = m) (i : Fin n) :
    finCongr h (finRotate n i) = finRotate m (finCongr h i) := by
  subst m
  rfl

private theorem card_subtype_of_subset {V : Type*} [DecidableEq V] (A S : Finset V) (h : A ⊆ S) :
    (A.subtype (· ∈ S)).card = A.card := by
  let e : ↥S ↪ V := Function.Embedding.subtype _
  have he : (A.subtype (· ∈ S)).map e = A := by
    ext v
    constructor
    · rintro hv
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      exact mem_subtype.mp hx
    · intro hv
      exact mem_map.mpr ⟨⟨v,h hv⟩,mem_subtype.mpr hv,rfl⟩
  exact (card_map e).symm.trans (congrArg Finset.card he)

private theorem induced_supported_semidegrees {V : Type*} [Fintype V]
    (D : Digraph V) (core : Finset V)
    (hSupport : ∀ x y, D.Adj x y → x ∈ core ∧ y ∈ core) (v : core) :
    inDegree (induced D core) v = inDegree D v.val ∧
    outDegree (induced D core) v = outDegree D v.val := by
  rw [induced_inDegree,induced_outDegree]
  have hi : InducedDigraphSampling.inProfile D v.val ⊆ core :=
    fun _ h => (hSupport _ _ (mem_filter.mp h).2).1
  have ho : InducedDigraphSampling.outProfile D v.val ⊆ core :=
    fun _ h => (hSupport _ _ (mem_filter.mp h).2).2
  rw [inter_eq_right.mpr hi,inter_eq_right.mpr ho,inProfile_card,outProfile_card]
  exact ⟨rfl,rfl⟩

private theorem superregular_shift_centre {V : Type*} [Fintype V]
    {D : Digraph V} {A B : Finset V} {η ε d ρ : ℝ}
    (h : IsSuperregularPair D η d A B) (hε : 0 ≤ ε-η) (hδ : |d-ρ| ≤ ε-η) :
    IsSuperregularPair D ε ρ A B := by
  have hη : η ≤ ε := by linarith
  obtain ⟨hReg,hDen,hOut,hIn⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro X hX Y hY hSX hSY
    exact (hReg X hX Y hY ((mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)).trans hSX)
      ((mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)).trans hSY)).trans_le hη
  · rw [show density D A B-ρ = (density D A B-d)+(d-ρ) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  · intro x hx
    rw [show (profileCount B (DirectedRobustExpansion.outProfile D x):ℝ)-ρ*B.card =
      (profileCount B (DirectedRobustExpansion.outProfile D x):ℝ)-d*B.card+(d-ρ)*B.card by ring]
    apply (abs_add_le _ _).trans
    rw [show |(d-ρ)*(B.card:ℝ)| = |d-ρ| * (B.card:ℝ) by rw [abs_mul,show |(B.card:ℝ)| = B.card from abs_of_nonneg (Nat.cast_nonneg _)]]
    have hB := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg B.card)
    linarith only [hOut x hx,hB]
  · intro y hy
    rw [show (profileCount A (DirectedRobustExpansion.inProfile D y):ℝ)-ρ*A.card =
      (profileCount A (DirectedRobustExpansion.inProfile D y):ℝ)-d*A.card+(d-ρ)*A.card by ring]
    apply (abs_add_le _ _).trans
    rw [show |(d-ρ)*(A.card:ℝ)| = |d-ρ| * (A.card:ℝ) by rw [abs_mul,show |(A.card:ℝ)| = A.card from abs_of_nonneg (Nat.cast_nonneg _)]]
    have hA := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg A.card)
    linarith only [hIn y hy,hA]

/-- The chord reserve and the marked cycles on the retained core.
The same coarse replacement is available for the parity absorber. -/
def RecutChordCycleCompletion
    {V : Type*} [Fintype V] {d₀ : ℝ} (param : ChordReserveParameters (d₀/2))
    {Z A B : Finset V} {DF GF DC GC : Digraph V}
    {p f ℓF ℓC sF sC nF nC r₁ r₂ r : ℕ}
    {fine : PaletteSpecialFactorInput p f ℓF sF nF Zᶜ A B DF GF}
    {coarse : PaletteSpecialFactorInput 1 7 ℓC sC nC Zᶜ A B DC GC}
    (finePaths : PaletteSpecialFactorWitness fine) (coarsePaths : PaletteSpecialFactorWitness coarse)
    (reserve : Digraph V) : Prop :=
  let k := f*(2*ℓF)
  ∃ (H : Digraph V) (First : PaletteSpecialFactorReplacement finePaths H)
        (CA : Digraph V) (Base : Digraph ↥Zᶜ) (c : ↥Zᶜ → Fin k),
        H ⊔ (reserve \ H) = reserve ∧ Disjoint H (reserve \ H) ∧
        CA ≤ H \ First.arcUnion ∧
        (∃ η : ℝ, 0 < η ∧ η ≤ param.ε₀ ∧
          ∀ i, IsLowerSuperregularPair H η (d₀/2)
            (coarse.clusters (0,i)) (coarse.clusters (0,finRotate _ i))) ∧
        (∀ v ∈ Zᶜ, inDegree (CA ⊔ First.arcUnion) v = r₁+r₂+sF ∧
          outDegree (CA ⊔ First.arcUnion) v = r₁+r₂+sF) ∧
        (∀ x y, CA.Adj x y → x ∈ Zᶜ ∧ y ∈ Zᶜ) ∧
        (∀ v : ↥Zᶜ, inDegree (induced CA Zᶜ) v = r₁+r₂ ∧
          outDegree (induced CA Zᶜ) v = r₁+r₂) ∧
        Nonempty (PaletteSpecialFactorReplacement coarsePaths (H \ (CA ⊔ First.arcUnion))) ∧
        (∀ j v, v ∈ coarse.clusters (0,j) → ∀ h : v ∈ Zᶜ,
          (c ⟨v,h⟩).val = j.val) ∧
        ∀ J : Digraph V,
          (∀ v, inDegree J v ≤ r ∧ outDegree J v ≤ r) →
          (∀ v : ↥Zᶜ, inDegree (induced J Zᶜ) v = r ∧ outDegree (induced J Zᶜ) v = r) →
          (∀ x y : ↥Zᶜ, (induced J Zᶜ).Adj x y →
            (x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A)) →
          Disjoint J CA →
        ∃ (Late : PaletteSpecialFactorReplacement finePaths ((reserve \ H) \ J))
          (cycles : Fin (r*(f*k)) → Equiv.Perm ↥Zᶜ),
        let e : ↥Zᶜ ↪ V := Function.Embedding.subtype _
        let P := induced J Zᶜ ⊔ induced CA Zᶜ ⊔ induced Late.arcUnion Zᶜ
        let D := P \ matchingUnion cycles
        (∀ i, HasSpanningCycle (fun x y => cycles i x = y)) ∧
        (∀ i j, i ≠ j → ∀ v, cycles i v ≠ cycles j v) ∧
        induced J Zᶜ ⊔ induced Late.arcUnion Zᶜ ≤ matchingUnion cycles ∧
        matchingUnion cycles ≤ P ∧ D = induced CA Zᶜ \ matchingUnion cycles ∧
        D ≤ Base ∧ liftDirectedPair e e D ≤ CA ∧
        (∃ mark : (Fin sF × (Fin p × Fin f)) ≃ Fin (r*(f*k)),
          (∀ a, induced (Late.paths a.2 a.1).unionPaths Zᶜ ≤ ⟨fun x y => cycles (mark a) x = y⟩) ∧
          ∀ i, ∃! a : Fin sF × (Fin p × Fin f),
            induced (Late.paths a.2 a.1).unionPaths Zᶜ ≤ ⟨fun x y => cycles i x = y⟩) ∧
        (∀ x y, D.Adj x y → c y = finRotate k (c x)) ∧
        (∀ v, inDegree D v = r₁+r₂+r-(p*f-1)*sF ∧ outDegree D v = r₁+r₂+r-(p*f-1)*sF) ∧
        ∃ F : Fin (r₁+r₂+r-(p*f-1)*sF) → Equiv.Perm ↥Zᶜ,
          matchingUnion F = D ∧ (∀ i v, c (F i v) = finRotate k (c v)) ∧
          ∀ i j, i ≠ j → ∀ v, F i v ≠ F j v

set_option maxHeartbeats 4500000 in
/-- Apply C.1(ii) to the original recut reserve. The paths are the
fine replacements chosen after the ordinary remainder, and the cycle containing each of their
marked intervals is recorded in the original interval coordinates. -/
theorem exists_chord_cycles_of_recut (ρ : ℝ) (hρ : 0 < ρ) (hρOne : ρ ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] {d₀ : ℝ}
      (param : ChordReserveParameters (d₀/2))
      {Z A B : Finset V} {DF GF DC GC : Digraph V}
      {p g u f₀ ℓF ℓC sF sC nF nC m d r₁ r₂ r t b dCount : ℕ}
      {fine : PaletteSpecialFactorInput p f₀ ℓF sF nF Zᶜ A B DF GF}
      {coarse : PaletteSpecialFactorInput 1 7 ℓC sC nC Zᶜ A B DC GC}
      (finePaths : PaletteSpecialFactorWitness fine) (coarsePaths : PaletteSpecialFactorWitness coarse)
      (reserve : Digraph V) (ε : ℝ),
      let f := f₀
      let k := f*(2*ℓF)
      let K : ℕ := (8*g^2*nC)/f+2*((2*d)*(13*((8*g^2*nC)/f)))
      802 ≤ g → 0 < u → f₀ = g*u → 0 < d → 0 < m → nC = 4*(2*d)*m →
      r₂ = r*(96*(2*d)*g^2*k) → sF = r*t → p*t = k →
      24*f ≤ 8*g^2*nC → 4*(2*d)*390*(8*g^2) ≤ f →
      b*10 = f*k → b*10 = dCount*3*g.choose 2 → 0 < dCount → 3*dCount ≤ Fintype.card ↥Zᶜ →
      300 ≤ f*p → nF*f ≤ 2*g^2*nC →
      N ≤ nC → 0 ≤ ε → ε ≤ ρ/512 → |(r₁:ℝ)/nC-ρ| ≤ ε-param.ηB →
      (K:ℝ) ≤ (ρ/512)*(nC:ℝ) → r*k*f^2 ≤ nC → (16:ℝ) ≤ (ρ/128)^2*(f:ℝ) →
      RecutChordAndReplacementReserves param finePaths coarsePaths reserve m r₁ r₂ r →
      RecutChordCycleCompletion (r₁ := r₁) (r₂ := r₂) (r := r) param finePaths coarsePaths reserve := by
  obtain ⟨N,hComplete⟩ := exists_bipartite_chord_cycles.{u} ρ hρ hρOne
  refine ⟨N,?_⟩
  intro V _ d₀ param Z A B DF GF DC GC p g u f₀ ℓF ℓC sF sC nF nC m d r₁ r₂ r t b dCount
    fine coarse finePaths coarsePaths reserve ε f k K
    hg hu hfu hd hm hNSize hR₂ hRounds hPC hLarge hFine hBC hCount hDCount hSize hSlotsMin hTouch
    hN hε hεMax hDensity hK hRoundSize hWinding hSetup
  subst f₀
  rcases hSetup with ⟨H,hH,hHalf,First,w,slots,rows,parent,colour,Base,Q,M,
    hCA,hApart,hDeg,hParityPairs,hSlots,hWidth,hParent,hLay,hRows,hCover,hQ,hDis,hM,hBase,hSupport,hCoarse,hLate⟩
  have hs : slots = d := by
    have h : (8*m)*slots = (8*m)*d := by
      calc
        (8*m)*slots = (2*slots)*(4*m) := by ring
        _ = nC := hSlots.symm
        _ = 4*(2*d)*m := hNSize
        _ = (8*m)*d := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h
  subst slots
  obtain ⟨hw,hFineCoarse⟩ := hWidth
  let width : Fin (7*(2*ℓC)) ≃ Fin k := finCongr hw.symm
  let L := (hLay.choose).castWidth hw.symm
  let cell (j : Fin k) := (coarse.clusters (0,width.symm j)).subtype (· ∈ Zᶜ)
  have hCell (v : ↥Zᶜ) : ∃ j, v ∈ cell j := by
    obtain ⟨⟨a,i⟩,hi⟩ := coarse.cluster_cover v.val v.prop
    have ha : a = 0 := Subsingleton.elim _ _
    refine ⟨width i,mem_subtype.mpr ?_⟩
    simpa only [width.symm_apply_apply,←ha] using hi
  let c (v : ↥Zᶜ) := (hCell v).choose
  have hC (i : Fin k) (v : ↥Zᶜ) (hv : v ∈ cell i) : c v = i := by
    by_contra hne
    have hh := coarse.cluster_disjoint (show (0,width.symm (c v)) ≠ (0,width.symm i) from
      fun he => hne (width.symm.injective (congrArg Prod.snd he)))
    exact disjoint_left.mp hh (mem_subtype.mp (hCell v).choose_spec) (mem_subtype.mp hv)
  have hFiber (i : Fin k) : ((univ : Finset ↥Zᶜ).filter (fun v => c v = i)) = cell i := by
    ext v
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hv => hv ▸ (hCell v).choose_spec,hC i v⟩
  have hCoarseCard (j : Fin k) : (cell j).card = nC := by
    exact (card_subtype_of_subset _ _ (coarse.cluster_in_core _)).trans (coarse.cluster_size _)
  have hQLabel (i : Fin w × Fin 4) (v : ↥Zᶜ) (hv : v ∈ Q i) : c v = width (parent i.1) := by
    apply hC
    apply mem_subtype.mpr
    simpa only [cell,width.symm_apply_apply] using hParent i.1 ((hRows i.1 v).mp ⟨i.2,hv⟩)
  have hSide (v : ↥Zᶜ) : v.val ∈ if L.shore (c v) then B else A := by
    have hv := hLay.choose_spec (width.symm (c v)) (mem_subtype.mp (hCell v).choose_spec)
    have he : L.shore (width (width.symm (c v))) = hLay.choose.shore (width.symm (c v)) :=
      hLay.choose.castWidth_shore hw.symm (width.symm (c v))
    rw [width.apply_symm_apply] at he
    rwa [he]
  have hBaseSupport (x y : ↥Zᶜ) (he : Base.Adj x y) : c y = finRotate k (c x) := by
    obtain ⟨i,hx,hy⟩ := hSupport x y he
    have hx' := hC (width i) x (mem_subtype.mpr (by simpa only [cell,width.symm_apply_apply] using hx))
    have hy' := hC (width (finRotate _ i)) y (mem_subtype.mpr (by simpa only [cell,width.symm_apply_apply] using hy))
    rw [hx',hy']
    exact chord_rotate_cast hw.symm i
  have hPairs (j : Fin k) : IsSuperregularPair Base ε ρ
      ((univ : Finset ↥Zᶜ).filter (fun v => c v = j))
      ((univ : Finset ↥Zᶜ).filter (fun v => c v = finRotate k j)) := by
    rw [hFiber,hFiber]
    apply superregular_shift_centre (d := (r₁:ℝ)/nC) _ ((abs_nonneg _).trans hDensity) hDensity
    have he : width.symm (finRotate k j) = finRotate _ (width.symm j) :=
      chord_rotate_cast hw j
    simpa only [cell,he] using hBase (width.symm j)
  have hWalkSize : 2 ≤ w := by
    have he := Fintype.card_congr L.clusterOrder
    simp only [Fintype.card_fin,Fintype.card_prod] at he
    have hk : 0 < k := Nat.mul_pos (by dsimp only [f]; positivity) (by have := fine.hℓ; omega)
    change w = (2*d)*k at he
    rw [he]
    exact (show 2 ≤ 2*d by omega).trans (Nat.le_mul_of_pos_right _ hk)
  let e : ↥Zᶜ ↪ V := Function.Embedding.subtype _
  let U := successorCellMatchingUnion Q ((finRotate w).prodCongr (Equiv.refl (Fin 4))) M
  let CA := liftDirectedPair e e Base ⊔ liftDirectedPair e e U
  have hCALift : induced CA Zᶜ = Base ⊔ U := by
    ext x y
    change (liftDirectedPair e e Base).Adj (e x) (e y) ∨ (liftDirectedPair e e U).Adj (e x) (e y) ↔
      Base.Adj x y ∨ U.Adj x y
    exact or_congr (liftDirectedPair_adj e e Base x y) (liftDirectedPair_adj e e U x y)
  have hDelete (v : V) (hv : v ∈ Zᶜ) :
      inDegree (CA ⊔ First.arcUnion) v = r₁+r₂+sF ∧
      outDegree (CA ⊔ First.arcUnion) v = r₁+r₂+sF := by
    have hDis : Disjoint CA First.arcUnion :=
      disjoint_iff_inf_le.mpr (fun _ _ he => (hCA he.1).2 he.2)
    obtain ⟨ho,hi⟩ := degrees_sup_of_disjoint _ _ (disjoint_iff_inf_le.mp hDis) v
    obtain ⟨hCI,hCO⟩ := hDeg v
    change inDegree CA v = _ at hCI
    change outDegree CA v = _ at hCO
    obtain ⟨hFI,hFO⟩ := First.arcUnion_semidegrees v
    rw [hi,ho,hCI,hCO,hFI,hFO,ite_eq_right (mem_compl.mp hv),ite_eq_left hv]
    exact ⟨rfl,rfl⟩
  have hCAcore (x y : V) (he : CA.Adj x y) : x ∈ Zᶜ ∧ y ∈ Zᶜ := by
    rcases he with ⟨x',y',rfl,rfl,_⟩ | ⟨x',y',rfl,rfl,_⟩ <;> exact ⟨x'.prop,y'.prop⟩
  have hCAdeg (v : ↥Zᶜ) :
      inDegree (induced CA Zᶜ) v = r₁+r₂ ∧ outDegree (induced CA Zᶜ) v = r₁+r₂ := by
    obtain ⟨hi,ho⟩ := induced_supported_semidegrees CA Zᶜ hCAcore v
    have hz := mem_compl.mp v.prop
    obtain ⟨hI,hO⟩ := hDeg v.val
    exact ⟨hi.trans (by simpa only [ite_eq_right hz] using hI),ho.trans (by simpa only [ite_eq_right hz] using hO)⟩
  refine ⟨H,First,CA,Base,c,hH,hHalf,hCA,hParityPairs,hDelete,hCAcore,hCAdeg,hCoarse,?_,?_⟩
  · intro j v hv h
    have hv' : (⟨v,h⟩ : ↥Zᶜ) ∈ cell (width j) := by
      apply mem_subtype.mpr
      simpa only [cell,width.symm_apply_apply] using hv
    exact (congrArg Fin.val (hC (width j) _ hv')).trans rfl
  intro J hJMax hJ hCross hJDis
  obtain ⟨Late⟩ := hLate J hJMax
  have hCross' (x y : ↥Zᶜ) (he : (induced J Zᶜ).Adj x y) :
      L.shore (c y) = !L.shore (c x) := by
    have hx := hSide x
    have hy := hSide y
    have Hxy := hCross x y he
    cases xSide : L.shore (c x) <;> cases ySide : L.shore (c y) <;>
      simp only [xSide,ySide,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
        Bool.false_eq_true] at hx hy ⊢
    · rcases Hxy with ⟨_,hyB⟩ | ⟨hxB,_⟩
      · exact (disjoint_left.mp fine.side_disjoint hy hyB).elim
      · exact (disjoint_left.mp fine.side_disjoint hx hxB).elim
    · rcases Hxy with ⟨hxA,_⟩ | ⟨_,hyA⟩
      · exact (disjoint_left.mp fine.side_disjoint hxA hx).elim
      · exact (disjoint_left.mp fine.side_disjoint hyA hy).elim
  let E := induced Late.arcUnion Zᶜ
  let J' := induced J Zᶜ
  have hSepE : Disjoint CA Late.arcUnion := by
    have hHalf' : CA ≤ H := hCA.trans sdiff_le
    have hL : Late.arcUnion ≤ reserve \ H := Late.arcUnion_le.trans sdiff_le
    exact hHalf.mono hHalf' hL
  have hSepJ : Disjoint J' (Base ⊔ U ⊔ E) := by
    rw [← hCALift]
    exact disjoint_iff_inf_le.mpr (fun _ _ he => he.2.elim
      (fun h => disjoint_iff_inf_le.mp hJDis ⟨he.1,h⟩)
      (fun h => (Late.arcUnion_le h).2 he.1))
  have hSepCA : Disjoint Base U := by
    exact disjoint_iff_inf_le.mpr (fun x y he => disjoint_iff_inf_le.mp hApart
      ⟨(liftDirectedPair_adj e e Base x y).mpr he.1,(liftDirectedPair_adj e e U x y).mpr he.2⟩)
  have hSepF : Disjoint (Base ⊔ U) E := by
    rw [← hCALift]
    exact disjoint_iff_inf_le.mpr (fun _ _ he => disjoint_iff_inf_le.mp hSepE he)
  have hEreg (v : ↥Zᶜ) : inDegree E v = sF ∧ outDegree E v = sF := by
    have hEcore (x y : V) (he : Late.arcUnion.Adj x y) : x ∈ Zᶜ ∧ y ∈ Zᶜ := by
      obtain ⟨i,c,j,rfl,rfl⟩ := Digraph.iSup_adj.mp he
      exact ⟨fine.cluster_in_core _ ((Late.paths c.1 i).part _ (Nat.zero_le _) c.2.isLt.le j),
        fine.cluster_in_core _ ((Late.paths c.1 i).part _ (Nat.zero_le _) c.2.isLt j)⟩
    obtain ⟨hi,ho⟩ := induced_supported_semidegrees Late.arcUnion Zᶜ hEcore v
    obtain ⟨hI,hO⟩ := Late.arcUnion_semidegrees v.val
    exact ⟨hi.trans (by simpa only [ite_eq_left v.prop] using hI),ho.trans (by simpa only [ite_eq_left v.prop] using hO)⟩
  have hAUreg (v : ↥Zᶜ) : inDegree (Base ⊔ U) v = r₁+r₂ ∧ outDegree (Base ⊔ U) v = r₁+r₂ := by
    rw [← hCALift]
    exact hCAdeg v
  have hApartJB : Disjoint J' Base := hSepJ.mono_right (le_sup_left.trans le_sup_left)
  have hApartJU : Disjoint J' U := hSepJ.mono_right (le_sup_right.trans le_sup_left)
  have hApartJUE : Disjoint (J' ⊔ U) E := disjoint_sup_left.mpr
    ⟨hSepJ.mono_right le_sup_right,hSepF.mono_left le_sup_right⟩
  have hApartB : Disjoint (J' ⊔ U ⊔ E) Base := disjoint_sup_left.mpr
    ⟨disjoint_sup_left.mpr ⟨hApartJB,hSepCA.symm⟩,(hSepF.mono_left le_sup_left).symm⟩
  have hUnion : (J' ⊔ U ⊔ E) ⊔ Base = J' ⊔ (Base ⊔ U) ⊔ E := by ac_rfl
  have hOuter : Disjoint (J' ⊔ (Base ⊔ U)) E := disjoint_sup_left.mpr
    ⟨hSepJ.mono_right le_sup_right,hSepF⟩
  have hReg (v : ↥Zᶜ) : inDegree ((J' ⊔ U ⊔ E) ⊔ Base) v = r₁+r₂+r+(r*t) ∧
      outDegree ((J' ⊔ U ⊔ E) ⊔ Base) v = r₁+r₂+r+(r*t) := by
    rw [hUnion]
    obtain ⟨hO,hI⟩ := degrees_sup_of_disjoint _ _ (disjoint_iff_inf_le.mp hOuter) v
    obtain ⟨hO',hI'⟩ := degrees_sup_of_disjoint _ _
      (disjoint_iff_inf_le.mp (hSepJ.mono_right le_sup_left)) v
    rw [hO,hI,hO',hI',(hJ v).1,(hJ v).2,(hEreg v).1,(hEreg v).2,(hAUreg v).1,(hAUreg v).2,hRounds]
    exact ⟨by omega,by omega⟩
  let cells (i : Fin p × Fin k) := (fine.clusters i).subtype (· ∈ Zᶜ)
  have hSizeC (i : Fin p × Fin k) : (cells i).card = nF :=
    (card_subtype_of_subset _ _ (fine.cluster_in_core _)).trans (fine.cluster_size i)
  have hDisC : Pairwise (fun i j => Disjoint (cells i) (cells j)) :=
    fun i j h => disjoint_left.mpr (fun _ hi hj =>
      disjoint_left.mp (fine.cluster_disjoint h) (mem_subtype.mp hi) (mem_subtype.mp hj))
  have hCoverC (v : ↥Zᶜ) : ∃ i, v ∈ cells i := by
    obtain ⟨i,hi⟩ := fine.cluster_cover v.val v.prop
    exact ⟨i,mem_subtype.mpr hi⟩
  have hLabelC (i : Fin p × Fin k) (v : ↥Zᶜ) (hv : v ∈ cells i) : c v = i.2 :=
    hC i.2 v (mem_subtype.mpr (hFineCoarse i.1 i.2 (mem_subtype.mp hv)))
  obtain ⟨F,hF,_,hFDis,hFUnion⟩ := Late.exists_ordinary_intervals
  -- The successor width in Lemma 9.7 is written as n+1.
  cases ℓF with
  | zero => have := fine.hℓ; omega
  | succ n =>
    let M' (i : Fin w × Fin 4) (a : Fin (r*(96*(2*d)*g^2*k))) := M i ((finCongr hR₂).symm a)
    let F' (i : Fin (r*t)) := F ((finCongr hRounds).symm i)
    have hU : successorCellMatchingUnion Q ((finRotate w).prodCongr (Equiv.refl (Fin 4))) M' = U := by
      ext x y
      constructor
      · rintro ⟨i,a,v,hx,hy⟩
        exact ⟨i,(finCongr hR₂).symm a,v,hx,hy⟩
      · rintro ⟨i,a,v,hx,hy⟩
        exact ⟨i,finCongr hR₂ a,v,hx,by simpa only [M',Equiv.symm_apply_apply] using hy⟩
    have hE : (⨆ i, ⨆ j, (F' i j).digraph) = E := by
      exact ((finCongr hRounds).symm.iSup_comp (g := fun i => ⨆ j, (F i j).digraph)).trans hFUnion
    have hRun := hComplete (n := 2*n+1) (r₁ := r₁) (G := induced ((reserve \ H) \ J) Zᶜ)
      J' Base hg hu hm hd hNSize hLarge hFine hBC hCount hDCount hSize hPC hSlotsMin hWalkSize
      c (fun i => width (parent i)) colour L Q M' cells nF hTouch F'
      hQ hQLabel hDis (fun i a a' h => hM i _ _ ((finCongr hR₂).symm.injective.ne h))
      hCover hSizeC hDisC hCoverC hLabelC
      (fun _ _ h => hFDis ((finCongr hRounds).symm.injective.ne h))
    dsimp only at hRun
    rw [hU,hE] at hRun
    have hKWidth : k = g*u*(2*n+1+1) := rfl
    obtain ⟨cycles,hh,ha,hUsed,hLe,⟨mark,hMark⟩,hD,hDegD⟩ :=
      hRun ε hN hε hεMax hK hRoundSize hWinding hJ hCross' hApartJU hApartJUE hApartB
        (fun j => (congrArg Finset.card (hFiber j)).trans (hCoarseCard j)) hPairs hBaseSupport (fun v => by simpa only [hR₂,hKWidth] using hReg v)
    have hDB : ((J' ⊔ U ⊔ E) ⊔ Base) \ matchingUnion cycles ≤ Base := by
      intro x y h
      rcases h.1 with he | he
      · exact (h.2 (hUsed he)).elim
      · exact he
    refine ⟨Late,cycles,hh,ha,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact sup_le_sup_right (le_sup_left : J' ≤ J' ⊔ U) E |>.trans hUsed
    · change matchingUnion cycles ≤ J' ⊔ induced CA Zᶜ ⊔ E
      rwa [hCALift,←hUnion]
    · change (J' ⊔ induced CA Zᶜ ⊔ E) \ matchingUnion cycles =
        induced CA Zᶜ \ matchingUnion cycles
      ext x y
      change (((J'.Adj x y ∨ (induced CA Zᶜ).Adj x y) ∨ E.Adj x y) ∧
        ¬ (matchingUnion cycles).Adj x y) ↔ _
      constructor
      · rintro ⟨h | h,hNo⟩
        · obtain h | h := h
          · exact (hNo (hUsed (Or.inl (Or.inl h)))).elim
          · exact ⟨h,hNo⟩
        · exact (hNo (hUsed (Or.inr h))).elim
      · rintro ⟨h,hNo⟩
        exact ⟨Or.inl (Or.inr h),hNo⟩
    · change (J' ⊔ induced CA Zᶜ ⊔ E) \ matchingUnion cycles ≤ Base
      rwa [hCALift,←hUnion]
    · have ht := liftDirectedPair_mono e e hDB
      exact (by simpa only [hCALift,←hUnion] using ht :
        liftDirectedPair e e ((J' ⊔ induced CA Zᶜ ⊔ E) \ matchingUnion cycles) ≤
          liftDirectedPair e e Base).trans le_sup_left
    · let reindex := (finCongr hRounds).prodCongr (Equiv.refl (Fin p × Fin f))
      let marked (a : Fin sF × (Fin p × Fin f)) := induced (Late.paths a.2 a.1).unionPaths Zᶜ
      let graphs (i : Fin (r*(f*k))) : Digraph ↥Zᶜ := ⟨fun x y => cycles i x = y⟩
      have hContains (a : Fin sF × (Fin p × Fin f)) : marked a ≤ graphs ((reindex.trans mark) a) := by
        have he := hMark (reindex a)
        have hIdx : (reindex a).1 = finCongr hRounds a.1 := rfl
        have hSecond : (reindex a).2 = a.2 := rfl
        change (F ((finCongr hRounds).symm (reindex a).1) (reindex a).2).digraph ≤ _ at he
        rw [hIdx,hSecond,Equiv.symm_apply_apply,hF] at he
        exact he
      refine ⟨reindex.trans mark,hContains,?_⟩
      apply unique_complete_mark_of_disjoint_cycles graphs marked (reindex.trans mark) _ _ hContains
      · intro i j hij
        exact disjoint_iff_inf_le.mpr (fun x _ he => ha i j hij x (he.1.trans he.2.symm))
      · intro a
        let A := Late.paths a.2 a.1
        let j : Fin nF := ⟨0,fine.hn⟩
        have hLen : 1 ≤ 2*(n+1) := by omega
        let x : ↥Zᶜ := ⟨A.vertex 0 j,fine.cluster_in_core _ (A.part 0 le_rfl (by omega) j)⟩
        let y : ↥Zᶜ := ⟨A.vertex 1 j,fine.cluster_in_core _ (A.part 1 (by decide) hLen j)⟩
        refine ⟨x,y,?_⟩
        change A.unionPaths.Adj x.val y.val
        exact Digraph.iSup_adj.mpr ⟨j,0,le_rfl,by omega,rfl,rfl⟩
    · intro x y he
      apply hD
      change ((J' ⊔ (induced CA Zᶜ) ⊔ E) \ matchingUnion cycles).Adj x y at he
      rwa [hCALift,←hUnion] at he
    · intro v
      change inDegree ((J' ⊔ induced CA Zᶜ ⊔ E) \ matchingUnion cycles) v = _ ∧
        outDegree ((J' ⊔ induced CA Zᶜ ⊔ E) \ matchingUnion cycles) v = _
      rw [hCALift,←hUnion,hRounds,hR₂,hKWidth]
      exact hDegD v
    · let D := ((J' ⊔ U ⊔ E) ⊔ Base) \ matchingUnion cycles
      have hD' : D = (J' ⊔ induced CA Zᶜ ⊔ E) \ matchingUnion cycles := by
        dsimp only [D]
        rw [hCALift,hUnion]
      have hR (v : ↥Zᶜ) :
          inDegree D v = r₁+r₂+r-(p*f-1)*sF ∧
          outDegree D v = r₁+r₂+r-(p*f-1)*sF := by
        rw [hRounds,hR₂,hKWidth]
        exact hDegD v
      obtain ⟨F,hF,hFDis⟩ := exists_permutation_factorization_of_regular D _ hR
      refine ⟨F,hF.trans hD',?_,hFDis⟩
      intro i v
      have hArc : D.Adj v (F i v) := by rw [←hF]; exact ⟨i,rfl⟩
      exact hD v (F i v) hArc

end OverfullWork.ChenShan.ExpandedCycleVisit
