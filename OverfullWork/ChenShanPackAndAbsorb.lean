module

public import OverfullWork.ChenShanRecutPackingHost
public import OverfullWork.ChenShanPackedCrossingAbsorption
public import OverfullWork.ChenShanCompletedMarkedFamilies

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedRobustExpansion BiUniversalWalkPadding
  DirectedSpanningConfiguration InducedDigraphSampling
open scoped Classical

universe u v

noncomputable local instance (priority := high) {V : Type*} {M : MultiGraph V} :
    DecidableEq (Copies M) := Classical.decEq _

section

variable {W : Type u} {V : Type v} {I : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I] [Fintype T]
variable (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V)
variable {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ : ℕ}
variable (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
  kMin K f (Fintype.card (Unit × Fin f × T)) L cellMin bOther m₀)

local notation "q" => Fintype.card (Unit × Fin f × T)
local notation "t" => Fintype.card (Copy (Fin f) I)
local notation "A" => Finset.map emb (R.shore false)
local notation "B" => Finset.map emb (R.shore true)
local notation "U" => (A ∪ B)
local notation "Y" => Finset.map emb (R.del false ∪ R.del true)
local notation "Hc" => (H \ restoredCoreEdges H Y)
local notation "restored" => MultiGraph.addCopies M (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))

/-- The output of §5.1.6 on a given recut. It retains the coloring
of the unused exterior copies, the matchings in their actual order,
and both completed families of marked cycles. -/
def RecutPackedCycles (ρ ξ εFinal d₀ : ℝ) (k g : ℕ) : Prop :=
  ∃ rounds : SpecialFactorRounds t f q (2*(L+1)) g (R.m/(3*R.h*f)) ρ ξ,
  ∃ P : RecutSpecialPathRealization (T := T) emb H M R k rounds.r₃ rounds.rDiamond εFinal d₀,
  ∃ (Habs CA : Digraph V) (Q : Digraph ↥(Uᶜ)ᶜ),
    let F₀ := (hostEdges (H.induce ((Uᶜ)ᶜ : Finset V)) (induced CA (Uᶜ)ᶜ ⊔ Q)).map
      (Function.Embedding.subtype (· ∈ (Uᶜ)ᶜ))
    let F := fromEdgeSet P.finePaths.realEdges ⊔ fromEdgeSet P.coarsePaths.realEdges ⊔ F₀
    let G := Hc \ F
    let N := paletteCopySubgraph restored (univ \ univ.biUnion P.selected)
    let k' := k-(q*(2*rounds.r₃)+7*(2*rounds.rDiamond))
    let edges := crossingPhysicalEdges G A B
    F ≤ Hc ∧ Habs ≤ P.reserve 0 ∧ CA ≤ Habs ∧ Q ≤ induced (Habs \ CA) (Uᶜ)ᶜ ∧
    q*(2*rounds.r₃)+7*(2*rounds.rDiamond) ≤ k ∧
    ∃ C : N.EdgeColoring k',
    PaletteMatchingBounds C A B (R.m * Finset.sup U (MultiGraph.degree restored)) ∧
    ∃ (Pck : CrossingMatchingHistory (crossingExteriorOmissions C A)
        (crossingExteriorOmissions C B) (fun x y => (x,y) ∈ edges) (range k'))
      (D : Digraph (↥A ⊕ ↥B)) (hAB : Disjoint A B),
      IsOrientationOf D (crossingSimpleGraph (edges \ Pck.used)) ∧
      (∀ v, inDegree D v = rounds.r ∧ outDegree D v = rounds.r) ∧
      let inc := (Equiv.Finset.union A B hAB).toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
      let J := liftDirectedPair inc inc D
      (∀ x y : ↥(Uᶜ)ᶜ, (induced J (Uᶜ)ᶜ ⊔ induced CA (Uᶜ)ᶜ ⊔ Q).Adj x y →
        (x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A)) ∧
      ∃ (CA' : Digraph V) (Pc : PaletteSpecialFactorReplacement
          (paletteWitnessCastCore (compl_compl U).symm P.coarsePaths) (Habs \ CA')),
        CA ≤ CA' ∧ CA' ≤ Habs ∧
        RecutSelectedPhaseMatchingFamilies (Z := Uᶜ) (r := rounds.r)
          (paletteWitnessCastCore (compl_compl U).symm P.finePaths) (P.reserve 0) Habs CA J Q CA' Pc

end

set_option maxHeartbeats 2600000 in
/-- Choose the matching thresholds before the recut. Use the actual
exterior coloring and the degree identity (5.15) to pack the crossing
matchings and pass their ordinary remainder to the same absorber. -/
theorem exists_uniform_recut_packed_cycles
    (T : Type) [Fintype T] (f K L bOther : ℕ) (ν τ α d₀ : ℝ)
    (param : ChordReserveParameters (d₀/2)) (ξ : ℝ)
    (hf : 0 < f) (hq : 0 < Fintype.card (Unit × Fin f × T))
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ {W : Type u} {V : Type v} {I : Type u} [Fintype W] [Fintype V] [Fintype I]
        (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj] (M : MultiGraph V)
        {side : W → Bool} {d ε θMax εFinal : ℝ} {kMin cellMin m₀ k g a : ℕ}
        (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
          kMin K f (Fintype.card (Unit × Fin f × T)) L cellMin bOther m₀),
        let A₀ (b : Bool) := ((univ : Finset W).filter (fun w => side w = b)).map emb
        ⌈240*param.ρ/ν⌉₊ ≤ kMin → N₀ ≤ m₀ → (a:ℝ) ≤ δ*k →
        (∀ b, Fintype.card (Side side b) = m₀) →
        (∀ x y, H.Adj x y → (x ∈ A₀ false ∧ y ∈ A₀ true) ∨ (x ∈ A₀ true ∧ y ∈ A₀ false)) →
        BipartiteExpandsAt (retainedDigraph (H.comap emb)) side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
        (∀ x, α*(m₀:ℝ) ≤ (inDegree (retainedDigraph (H.comap emb)) x:ℝ)) →
        (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
        (∀ v ∈ A₀ false ∪ A₀ true, M.degree v ≤ a) →
        k ≤ 2*R.m →
        RecutSpecialPathsWithParityCycles (T := T) emb H M R param εFinal ξ (k := k) (g := g) →
        RecutPackedCycles (T := T) emb H M R param.ρ ξ εFinal d₀ k g := by
  let tMax := 3*f*(K+1)
  let q := Fintype.card (Unit × Fin f × T)
  let B₀ := bOther*(12*K*q*(2*(L+1)))
  let a₁ := 3*α/4
  have ha₁ : 0 < a₁ := by dsimp [a₁]; positivity
  have htMax : 0 < tMax := by dsimp [tMax]; positivity
  obtain ⟨γ,p,hγ,hγOne,hp,hpγ,hγSize⟩ := exists_recut_crossing_reserve_rate ξ tMax hξ htMax
  let σ := min (2*τ) (p*a₁/200)
  let μ := min (ν/4) (a₁*σ/8)
  have hσ : 0 < σ := lt_min (by linarith only [hν,hντ]) (by positivity)
  have hμ : 0 < μ := lt_min (by positivity) (by positivity)
  have hμσ : μ ≤ σ := by
    apply (min_le_right _ _).trans
    have h : a₁ ≤ 1 := by dsimp [a₁]; linarith only [hα,hαOne]
    nlinarith only [mul_le_mul_of_nonneg_right h hσ.le,hσ]
  have hσp : σ < p*a₁/100 := (min_le_right _ _).trans_lt (by linarith only [mul_pos hp ha₁])
  obtain ⟨err,hErr,Npack,hPack⟩ := exists_physical_crossing_packing.{v}
    a₁ γ p μ σ ha₁ hγ hγOne hp hpγ hμ hμσ hσp
  let capRate := err*a₁/2
  have hCapRate : 0 < capRate := by dsimp [capRate]; positivity
  let N := max (max 1 Npack) (max ⌈(tMax:ℝ)/(2*param.ρ)⌉₊
    (max ⌈4/err⌉₊ ⌈(4*B₀:ℝ)/capRate⌉₊))
  let N₀ := max (N+B₀) ⌈(B₀:ℝ)/(min (ν/2) (α/4))⌉₊
  refine ⟨capRate/4,by positivity,N₀,?_⟩
  intro W V I _ _ _ emb H _ M side d ε θMax εFinal kMin cellMin m₀ k g a R
    A₀ hLow hN₀ ha hSides hCross hExpand hMin hRegular hExt hkUpper hPaths
  let A := (R.shore false).map emb
  let B := (R.shore true).map emb
  let U := A ∪ B
  let Y := (R.del false ∪ R.del true).map emb
  let Hc := H \ restoredCoreEdges H Y
  let restored := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))
  let cap := U.sup restored.degree
  have hAB : Disjoint A B := (disjoint_map emb).mpr R.shore_disjoint
  have hA : A.card = R.m := (card_map _).trans (R.shore_card false)
  have hB : B.card = R.m := (card_map _).trans (R.shore_card true)
  have hη : 0 < min (ν/2) (α/4) := lt_min (by positivity) (by positivity)
  obtain ⟨hN,hRemoved⟩ := R.retained_crossing_size emb H _ hη N hSides hN₀
  have hm : 0 < R.m := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans ((le_max_left _ _).trans hN))
  have hMle : R.m ≤ m₀ := by
    have hS := card_sdiff_add_card_eq_card (R.deleted false).1
    rw [R.shore_card false,← Fintype.card_subtype,hSides false] at hS
    omega
  have hm₀ : 0 < m₀ := hm.trans_le hMle
  have hNpack := (le_max_right 1 Npack).trans ((le_max_left _ _).trans hN)
  have hRMass := (le_max_left ⌈(tMax:ℝ)/(2*param.ρ)⌉₊ _).trans ((le_max_right _ _).trans hN)
  have hSizeOrd := (le_max_right ⌈(tMax:ℝ)/(2*param.ρ)⌉₊ _).trans ((le_max_right _ _).trans hN)
  have hSize₀ : (4:ℝ)/err ≤ R.m :=
    (Nat.le_ceil ((4:ℝ)/err)).trans (by exact_mod_cast (le_max_left ⌈4/err⌉₊ _).trans hSizeOrd)
  have hSize : 4 ≤ err*(R.m:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hErr).mp hSize₀
  have hB₀ : (4*B₀:ℝ) ≤ capRate*(R.m:ℝ) := by
    have hCut : ((⌈(4*B₀:ℝ)/capRate⌉₊:ℕ):ℝ) ≤ R.m := by
      exact_mod_cast (le_max_right ⌈4/err⌉₊ ⌈(4*B₀:ℝ)/capRate⌉₊).trans hSizeOrd
    have h := (div_le_iff₀ hCapRate).mp ((Nat.le_ceil ((4*B₀:ℝ)/capRate)).trans hCut)
    simpa only [mul_comm] using h
  have hMassCut : ⌈((3*f*K:ℕ):ℝ)/(2*param.ρ)⌉₊ ≤ R.m := by
    apply le_trans (Nat.ceil_mono _) hRMass
    apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) param.rho_pos.le)
    exact_mod_cast Nat.mul_le_mul_left (3*f) (Nat.le_succ K)
  obtain ⟨hRound,hLoss⟩ := R.crossing_cluster_cutoffs emb H param.ρ param.rho_pos hν hf hq hLow hMassCut
  have hSmallOld (b : Bool) (x : V) (hx : x ∈ A₀ b) : M.degree x ≤ a := by
    cases b
    · exact hExt x (mem_union_left _ hx)
    · exact hExt x (mem_union_right _ hx)
  have hCapNat := R.restored_exterior_cap emb H M a hSmallOld
  change cap ≤ a+2*B₀ at hCapNat
  have hCapR : (cap:ℝ) ≤ (a:ℝ)+2*B₀ := by exact_mod_cast hCapNat
  have hUpperR : (k:ℝ) ≤ 2*R.m := by exact_mod_cast hkUpper
  have hCap : (cap:ℝ) ≤ err*(3*α/4)*(R.m:ℝ)/2 := by
    rw [show err*(3*α/4)*(R.m:ℝ)/2 = capRate*(R.m:ℝ) by dsimp [capRate,a₁]; ring]
    have h := mul_le_mul_of_nonneg_left hUpperR (by positivity : 0 ≤ capRate/4)
    nlinarith only [hB₀,h,ha,hCapR]
  have hSideOf {x : W} {b : Bool} (hx : emb x ∈ A₀ b) : side x = b := by
    obtain ⟨y,hy,he⟩ := mem_map.mp hx
    simpa only [emb.injective he] using (mem_filter.mp hy).2
  have hCross' x y (hxy : H.Adj (emb x) (emb y)) : side y = !side x := by
    rcases hCross _ _ hxy with h | h
    · simp [hSideOf h.1,hSideOf h.2]
    · simp [hSideOf h.1,hSideOf h.2]
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (R.shore false).card from (R.shore_card false).symm ▸ hm)
  have hHostDeg : inDegree (retainedDigraph (H.comap emb)) w ≤ H.degree (emb w) := by
    rw [← H.card_neighborFinset_eq_degree]
    unfold inDegree inNeighbours
    rw [← card_map emb]
    apply card_le_card
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    exact (H.mem_neighborFinset _ _).mpr
      (show H.Adj (emb z) (emb w) from (mem_filter.mp hz).2).symm
  have hKLower : α*(R.m:ℝ) ≤ k := by
    have hk := hRegular (emb w)
    rw [MultiGraph.degree_addCopies,MultiGraph.degree_ofSimpleGraph] at hk
    have hDeg : (inDegree (retainedDigraph (H.comap emb)) w:ℝ) ≤ k := by
      exact_mod_cast hHostDeg.trans (by omega)
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hMle) hα.le).trans ((hMin w).trans hDeg)
  obtain ⟨rounds,P,Habs,CA,Q,hHabs,hCA,hQ,hCore,hAbs,hF,hCount⟩ := hPaths.residual_graph param hq
    (fun v => by
      simpa only [MultiGraph.degree_addCopies,MultiGraph.degree_ofSimpleGraph,← ncard_neighborSet] using hRegular v)
  let F₀ := (hostEdges (H.induce ((Uᶜ)ᶜ : Finset V)) (induced CA (Uᶜ)ᶜ ⊔ Q)).map
    (Function.Embedding.subtype (· ∈ (Uᶜ)ᶜ))
  let F := fromEdgeSet P.finePaths.realEdges ⊔ fromEdgeSet P.coarsePaths.realEdges ⊔ F₀
  let G := Hc \ F
  let N' := paletteCopySubgraph restored (univ \ univ.biUnion P.selected)
  let k' := k-(q*(2*rounds.r₃)+7*(2*rounds.rDiamond))
  let s := q*rounds.r₃+7*rounds.rDiamond
  have hDiv : f ∣ q := ⟨Fintype.card T,by simp [q]⟩
  have hDim := R.special_factor_dimensions hf hq hDiv
  have hMass := hDim.2.2.2.symm
  obtain ⟨hEq,hDense,hCapSmall,hColorSmall⟩ := crossing_recut_margins rounds
    hq hm hErr hα (by linarith only [hντ,hτα,hα]) hKLower hkUpper hMass hRound hLoss hCap hSize
  have hReserve : γ*R.m ≤ (2*rounds.r:ℕ) := by
    have h := special_rounds_positive_matching_reserve rounds hm (hDim.2.1.trans (Nat.mul_le_mul_left (3*f) (Nat.le_succ K))) hMass γ hγ hγSize
    push_cast
    exact h.le
  have hDel : ∀ v ∈ U, F.degree v ≤ 2*(s-rounds.r) := by
    intro v hv
    simpa only [F,F₀,s,← ncard_neighborSet] using (hCount v hv).2
  have hExp' := R.crossing_expansion_for_packing emb H rounds F p N hf hq hν hα hαOne hντ hτα hp
    hm₀ hSides hCross' hExpand hMin hRound hLoss hDel hN₀
  have hExpG : CrossingExpandsReal (crossingPhysicalEdges G A B) μ σ := hExp'.2.2.2.2
  have hCrossG := R.retained_crossing_support emb H F hCross
  have hDegreeG : ∀ v ∈ U, G.degree v + N'.degree v = k'+2*rounds.r := by
    intro v hv
    have h := (hCount v hv).1.trans hEq
    simp only [G,Hc,F,F₀,N',restored,Y,k',U,A,B,q,← ncard_neighborSet] at h ⊢
    convert h using 4
    ext b
    simp only [mem_sdiff,mem_biUnion]
  obtain ⟨C,hBounds⟩ := P.remainder
  change N'.EdgeColoring k' at C
  change PaletteMatchingBounds C A B (A.card*cap) at hBounds
  have hBds : PaletteMatchingBounds C A B (R.m*cap) := by simpa only [hA] using hBounds
  have hNDeg (v : V) (hv : v ∈ U) : N'.degree v ≤ cap :=
    (paletteCopySubgraph_degree_le restored _ v).trans (le_sup hv)
  have hNominal : a₁*(R.m:ℝ) ≤ ((k'+2*rounds.r:ℕ):ℝ) := by
    change (3*α/4)*(R.m:ℝ) ≤ _
    exact hDense.trans (by exact_mod_cast Nat.le_add_right k' (2*rounds.r))
  obtain ⟨Pck,D,hD,hDreg⟩ := hPack G A B R.m k' rounds.r cap N' C hNpack hA hB hAB
    hNominal hReserve hExpG hCrossG hDegreeG hBds hNDeg hCapSmall hColorSmall
  let inc := (Equiv.Finset.union A B hAB).toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let J := liftDirectedPair inc inc D
  have hSwitch : ∀ x y : ↥(Uᶜ)ᶜ, (induced J (Uᶜ)ᶜ ⊔ induced CA (Uᶜ)ᶜ ⊔ Q).Adj x y →
      (x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A) := by
    have hJ := (lift_crossing_ordinary_remainder G A B hAB Pck.used D rounds.r hD hDreg).1
    have hRetained := (R.ambient_partition emb).2.2.2.2.2
    have hNot (v : ↥(Uᶜ)ᶜ) : v.val ∉ Y := by
      have hv : v.val ∈ U := by simpa only [compl_compl] using v.property
      rcases mem_union.mp hv with h | h
      · have hf : v.val ∈ (R.shore false).map emb := h
        rw [← (hRetained false).1] at hf
        exact (show v.val ∈ A₀ false ∧ v.val ∉ Y by simpa only [mem_sdiff] using hf).2
      · have ht : v.val ∈ (R.shore true).map emb := h
        rw [← (hRetained true).1] at ht
        exact (show v.val ∈ A₀ true ∧ v.val ∉ Y by simpa only [mem_sdiff] using ht).2
    have hHost (x y : V) (h : (P.reserve 0).Adj x y) : H.Adj x y :=
      H.mem_edgeSet.mp (P.reserve_in_host 0 ⟨x,y,h,rfl⟩)
    have hCross0 := R.retained_crossing_support emb H (⊥ : SimpleGraph V) hCross
    intro x y hx
    have hxy : H.Adj x.val y.val := by
      change (J.Adj x.val y.val ∨ CA.Adj x.val y.val) ∨ Q.Adj x y at hx
      rcases hx with (h | h) | h
      · exact (hJ _ _ h).1.1
      · exact hHost _ _ (hHabs (hCA h))
      · exact hHost _ _ (hHabs (hQ h).1)
    exact hCross0 x.val y.val ⟨⟨hxy,fun h => h.2.elim (hNot x) (hNot y)⟩,id⟩
  have hG : G ≤ H \ F := fun _ _ h => ⟨h.1.1,h.2⟩
  have hF₀ : F₀ ≤ F := le_sup_right
  obtain ⟨CA',Pc,hCA',hAbs',hCycles⟩ :=
    hAbs.apply_crossing_orientation H F G hG hAB (compl_compl U) hCore hF₀ Pck.used D hD hDreg
  have hK' : 0 < k' := by
    exact_mod_cast (mul_pos ha₁ (show (0:ℝ) < R.m by exact_mod_cast hm)).trans_le hDense
  have hSpecial : q*(2*rounds.r₃)+7*(2*rounds.rDiamond) ≤ k := by
    dsimp only [k'] at hK'
    omega
  exact ⟨rounds,P,Habs,CA,Q,hF,hHabs,hCA,hQ,hSpecial,C,hBds,Pck,D,hAB,hD,hDreg,hSwitch,
    CA',Pc,hCA',hAbs',hCycles.complete_selected_matchings (compl_compl U) hSwitch⟩

set_option maxHeartbeats 3000000 in
/-- From the original host through §5.1.6, with the packing thresholds chosen before the original recut. -/
theorem exists_sampled_recut_packed_cycles_from_host
    (ν τ α densityCut : ℝ) (kMin cellMin bClean bOther z g : ℕ) (hg : 802 ≤ g)
    (β θ₀ C degreeRate ηMax d₀ : ℝ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate) (hηMax : 0 < ηMax)
    (hd₀ : 0 < d₀) (hd₀One : d₀ ≤ 1)
    (hFloor : d₀ ≤ (min (densityCut/4) ((α/4)/4)/4)/40) :
    let L := ⌈72/(ν/4)^4⌉₊
    ∃ f ≥ 1, 7 ∣ f ∧ ∃ param : ChordReserveParameters (d₀/2),
      ∃ εFinal : ℝ, 0 < εFinal ∧
        ∃ Hmin : ℕ, 0 < Hmin ∧
        ∃ θMax ε ξ cap : ℝ, 0 < ε ∧ 0 < ξ ∧ 0 < cap ∧
        ∃ N K Nk : ℕ,
        ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V] [Nonempty V]
          (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
          (M : MultiGraph V) (side : W → Bool) (m₀ k a : ℕ) (special : Finset V),
          let D : Digraph W := ⟨fun x y => H.Adj (emb x) (emb y)⟩
          let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
          N ≤ m₀ → Nk ≤ k → (a:ℝ) ≤ cap*k →
          (∀ bit, Fintype.card (Side side bit) = m₀) →
          (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
          BipartiteExpandsAt D side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
          (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
          (k:ℝ) ≤ degreeRate*m₀ → (Fintype.card V:ℝ) ≤ C*k →
          Even (Fintype.card V) →
          (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
          (∀ v ∈ A false ∪ A true, M.degree v ≤ a) → Nonempty (M.EdgeColoring k) →
          (∀ x ∉ A false ∪ A true, x ∉ special →
            β*k ≤ (M.degreeInto (A false ∪ A true) x:ℝ) ∧
            (M.degreeInto (A false ∪ A true) x - (M.neighboursInto (A false ∪ A true) x).card ≤ a ∨
              β*k ≤ min ((M.neighboursInto (A false) x).card:ℝ)
                ((M.neighboursInto (A true) x).card:ℝ))) →
          special.card ≤ z →
          ∃ (I : Type u) (hI : Fintype I), letI := hI
            ∃ rMin ≥ kMin, ∃ minCell ≥ cellMin,
            ∃ R : FixedDensityRecut (I := I) D side ν τ α (densityCut/2) ε θMax
              rMin K f (Fintype.card (Unit × Fin f × Fin f)) L minCell bOther m₀,
            k ≤ 2*R.m ∧
            RecutPackedCycles (T := Fin f) emb H M R param.ρ ξ εFinal d₀ k g := by
  intro L
  let low := max kMin ⌈240/ν⌉₊
  obtain ⟨f,hf,hSeven,param,hρOne,εFinal,hFinal,Hmin,hHmin,θMax,ε,ξ,cap,hε,hξ,hCap,N,K,Nk,hHost⟩ :=
    exists_sampled_recut_parity_cycles_from_host.{u,v} ν τ α densityCut low cellMin bClean bOther z g hg
      β θ₀ C degreeRate ηMax d₀ hν hα hαOne hντ hτα hd hdν hdα hbClean hbOther
      hβ hβOne hθ hθβ hC hDegreeRate hηMax hd₀ hd₀One hFloor
  have hq : 0 < Fintype.card (Unit × Fin f × Fin f) := by
    simp only [Fintype.card_prod,Fintype.card_unit,Fintype.card_fin,one_mul]
    exact Nat.mul_pos hf hf
  obtain ⟨δ,hδ,Npack,hPack⟩ := exists_uniform_recut_packed_cycles.{u,v}
    (Fin f) f K L bOther ν τ α d₀ param ξ hf hq hν hα hαOne hντ hτα hξ
  refine ⟨f,hf,hSeven,param,εFinal,hFinal,Hmin,hHmin,θMax,ε,ξ,min cap δ,hε,hξ,
    lt_min hCap hδ,max N Npack,K,Nk,?_⟩
  intro W V _ _ _ emb H _ M side m₀ k a special D A
    hN hk ha hSides hCross hExpand hMin hUpper hSize hEven hReg hCore hColour hRows hz
  have hOld : (a:ℝ) ≤ cap*k :=
    ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hNew : (a:ℝ) ≤ δ*k :=
    ha.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  obtain ⟨I,hI,rMin,hLow,minCell,hCell,R,hDegree,hPaths⟩ := hHost emb H M side m₀ k a special
    ((le_max_left _ _).trans hN) hk hOld hSides hCross hExpand hMin hUpper hSize hEven
    hReg hCore hColour hRows hz
  let _ := hI
  have hρCut : 240*param.ρ/ν ≤ 240/ν :=
    div_le_div_of_nonneg_right (by linarith only [hρOne]) hν.le
  have hLow' : ⌈240*param.ρ/ν⌉₊ ≤ rMin :=
    (Nat.ceil_mono hρCut).trans ((le_max_right _ _).trans hLow)
  exact ⟨I,hI,rMin,(le_max_left _ _).trans hLow,minCell,hCell,R,hDegree,
    hPack emb H M R hLow' ((le_max_right _ _).trans hN) hNew hSides hCross hExpand hMin
      hReg hCore hDegree hPaths⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
