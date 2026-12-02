module

public import OverfullWork.KuhnOsthusWoundChordRounds
public import OverfullWork.KuhnOsthusLemma97Assembly

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion InducedDigraphSampling DirectedRegularPairs
open scoped Classical

universe u

private def emptyComplementEquiv (V : Type*) [Fintype V] : V ≃ ↥((∅ : Finset V)ᶜ) where
  toFun x := ⟨x,by simp⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv x := Subtype.ext rfl

private def emptyComplementCellEquiv {V : Type*} [Fintype V] (A : Finset V) :
    A ≃ (A.map (emptyComplementEquiv V).toEmbedding : Finset ↥((∅ : Finset V)ᶜ)) where
  toFun x := ⟨_,mem_map.mpr ⟨x,x.prop,rfl⟩⟩
  invFun x := ⟨x.val.val,by
    obtain ⟨y,hy,he⟩ := mem_map.mp x.prop
    exact congrArg Subtype.val he ▸ hy⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Subtype.ext rfl)

private theorem induced_emptyComplement_degree {V : Type*} [Fintype V]
    (G : Digraph V) (v : ↥((∅ : Finset V)ᶜ)) :
    inDegree (induced G (∅ : Finset V)ᶜ) v = inDegree G v.val ∧
    outDegree (induced G (∅ : Finset V)ᶜ) v = outDegree G v.val := by
  rw [induced_inDegree,induced_outDegree]
  simp only [compl_empty,univ_inter,inProfile_card,outProfile_card,and_self]

private theorem walk_bank_on_emptyComplement {V J : Type*} [Fintype V]
    (Q : J → Finset V) (s : Equiv.Perm J) {b : ℕ}
    (M : ∀ i, Fin b → Q i ≃ Q (s i)) :
    let Q' i := (Q i).map (emptyComplementEquiv V).toEmbedding
    let M' i j := (emptyComplementCellEquiv (Q i)).symm.trans
      ((M i j).trans (emptyComplementCellEquiv (Q (s i))))
    let e : ↥((∅ : Finset V)ᶜ) ↪ V := Function.Embedding.subtype _
    liftDirectedPair e e (successorCellMatchingUnion Q' s M') =
      successorCellMatchingUnion Q s M := by
  intro Q' M' e
  ext x y
  constructor
  · rintro ⟨v,w,rfl,rfl,i,j,a,ha,hb⟩
    exact ⟨i,j,(emptyComplementCellEquiv (Q i)).symm a,
      congrArg Subtype.val ha,congrArg Subtype.val hb⟩
  · rintro ⟨i,j,a,rfl,rfl⟩
    let a' := emptyComplementCellEquiv (Q i) a
    let b' := emptyComplementCellEquiv (Q (s i)) (M i j a)
    refine ⟨a',b',rfl,rfl,i,j,a',rfl,?_⟩
    change (M' i j a').val = b'.val
    simp only [M',Equiv.trans_apply,a',Equiv.symm_apply_apply,b']

private theorem superregular_induced_emptyComplement {V : Type*} [Fintype V]
    (G : Digraph V) (A B : Finset V) (ε ρ : ℝ)
    (h : IsSuperregularPair G ε ρ A B) :
    IsSuperregularPair (induced G (∅ : Finset V)ᶜ) ε ρ
      (A.map (emptyComplementEquiv V).toEmbedding) (B.map (emptyComplementEquiv V).toEmbedding) := by
  let e : ↥((∅ : Finset V)ᶜ) ↪ V := Function.Embedding.subtype _
  change IsSuperregularPair (pullDirectedPair e e G) ε ρ _ _
  apply superregular_pullDirectedPair
  have he (S : Finset V) : (S.map (emptyComplementEquiv V).toEmbedding).map e = S := by
    rw [map_map,show (emptyComplementEquiv V).toEmbedding.trans e = Function.Embedding.refl V from
      Function.Embedding.ext (fun _ => rfl),map_refl]
  rwa [he,he]

private theorem layout_with_numbered_parent {I : Type*} {s : Equiv.Perm I} {w d : ℕ}
    {parent : Fin w → I} {colour : Fin w → Bool}
    (W : BiWalkOccurrenceLayout s parent colour d) {p : Fin w → I} (he : parent = p) :
    ∃ L : BiWalkOccurrenceLayout s p colour d, L.shore = W.shore := by
  subst p
  exact ⟨W,rfl⟩

private theorem replace_prepared_host {V I J : Type*} [Fintype V]
    {Z : Finset V} {c : ↥Zᶜ → I} {s : Equiv.Perm I} {K : ℕ}
    {P Q : Digraph V} (S : PreparedChordSystems P Z c s K J) (h : P = Q) :
    ∃ T : PreparedChordSystems Q Z c s K J, T.system = S.system := by
  subst Q
  exact ⟨S,rfl⟩

set_option maxHeartbeats 5000000 in
/-- Bipartite chord absorption on the retained vertex type. Every
original interval is carried by its own cycle, and the unused base
arcs form the exact regular successor residue. -/
theorem exists_bipartite_chord_cycles (ρ : ℝ) (hρ : 0 < ρ) (hρOne : ρ ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] {r g u n p t d w a m b dCount r₁ : ℕ}
      {G : Digraph V} (H Base : Digraph V)
      (hg : 802 ≤ g) (hu : 0 < u) (ha : 0 < a) (hd : 0 < d)
      (hm : m = 4*(2*d)*a) (hLarge : 24*(g*u) ≤ 8*g^2*m)
      (hFine : 4*(2*d)*390*(8*g^2) ≤ g*u)
      (hBC : b*10 = (g*u)*((g*u)*(n+1))) (hCount : b*10 = dCount*3*g.choose 2)
      (hCountPos : 0 < dCount) (hSize : 3*dCount ≤ Fintype.card V)
      (hPC : p*t = (g*u)*(n+1)) (hSlotsMin : 300 ≤ (g*u)*p) (hWalkSize : 2 ≤ w),
      let f := g*u
      let k := f*(n+1)
      let s := finRotate k
      let r₂ := r*(96*(2*d)*g^2*k)
      let scale := (8*g^2*m)/f
      let K := scale+2*((2*d)*(13*scale))
      ∀ (c : V → Fin k) (parent : Fin w → Fin k) (colour : Fin w → Bool)
        (W : BiWalkOccurrenceLayout s parent colour d)
        (Q : Fin w × Fin 4 → Finset V)
        (M : ∀ j : Fin w × Fin 4, Fin r₂ → Q j ≃ Q (finRotate w j.1,j.2))
        (C : Fin p × Fin k → Finset V) (mStyle : ℕ) (hTouch : mStyle*(g*u) ≤ 2*g^2*m),
      let next := (Equiv.refl (Fin p)).prodCongr (finRotate f)
      let A (j : Fin p × Fin f) := univ.biUnion (fun i : Fin (n+1) => C (j.1,intervalPosition j.2 i))
      let S (j : Fin p × Fin f) := C (j.1,intervalPosition j.2 (0 : Fin (n+1)))
      ∀ (F : Fin (r*t) → ∀ j, OriginalInterval G ∅ (A j ∪ S (next j)) (S j) (S (next j))),
      (∀ j, (Q j).card = a) → (∀ j v, v ∈ Q j → c v = parent j.1) →
      Pairwise (fun i j => Disjoint (Q i) (Q j)) →
      (∀ j i i', i ≠ i' → ∀ x, M j i x ≠ M j i' x) →
      (∀ v, ∃ j, v ∈ Q j) →
      (∀ j, (C j).card = mStyle) →
      Pairwise (fun i j => Disjoint (C i) (C j)) →
      (∀ v, ∃ j, v ∈ C j) → (∀ j v, v ∈ C j → c v = j.2) →
      Pairwise (fun i j => Disjoint (⨆ v, (F i v).digraph) (⨆ v, (F j v).digraph)) →
      let E := ⨆ i, ⨆ j, (F i j).digraph
      let U := successorCellMatchingUnion Q ((finRotate w).prodCongr (Equiv.refl (Fin 4))) M
      let P := H ⊔ U ⊔ E
      let X (i : Fin k) := (univ : Finset V).filter (fun v => c v = i)
      ∀ ε : ℝ,
      N ≤ m → 0 ≤ ε → ε ≤ ρ/512 → (K:ℝ) ≤ (ρ/512)*(m:ℝ) →
      r*k*f^2 ≤ m → (16:ℝ) ≤ (ρ/128)^2*(f:ℝ) →
      (∀ v, inDegree H v = r ∧ outDegree H v = r) →
      (∀ x y, H.Adj x y → W.shore (c y) = !W.shore (c x)) →
      Disjoint H U → Disjoint (H ⊔ U) E → Disjoint P Base →
      (∀ j, (X j).card = m) →
      (∀ j, IsSuperregularPair Base ε ρ (X j) (X (s j))) →
      (∀ x y, Base.Adj x y → c y = s (c x)) →
      (∀ v, inDegree (P ⊔ Base) v = r₁+r₂+r+(r*t) ∧ outDegree (P ⊔ Base) v = r₁+r₂+r+(r*t)) →
      ∃ cycles : Fin (r*(f*k)) → Equiv.Perm V,
        (∀ i, HasSpanningCycle (fun x y => cycles i x = y)) ∧
        (∀ i j, i ≠ j → ∀ v, cycles i v ≠ cycles j v) ∧
        P ≤ matchingUnion cycles ∧ matchingUnion cycles ≤ P ⊔ Base ∧
        (∃ mark : (Fin (r*t) × (Fin p × Fin f)) ≃ Fin (r*(f*k)),
          ∀ a, (F a.1 a.2).digraph ≤ ⟨fun x y => cycles (mark a) x = y⟩) ∧
        let D := (P ⊔ Base) \ matchingUnion cycles
        (∀ x y, D.Adj x y → c y = s (c x)) ∧
        ∀ v, inDegree D v = r₁+r₂+r-(p*f-1)*(r*t) ∧
          outDegree D v = r₁+r₂+r-(p*f-1)*(r*t) := by
  obtain ⟨N,hComplete⟩ := kuhn_osthus_lemma_9_7_of_prepared_rounds.{u} ρ hρ hρOne
  refine ⟨N,?_⟩
  intro V _ r g u n p t d w a m b dCount r₁ G H Base hg hu ha hd hm hLarge hFine
    hBC hCount hCountPos hSize hPC hSlotsMin hWalkSize f k s r₂ scale K
    c parent colour W Q M C mStyle hTouch next A S F
    hQ hParent hQDis hM hQCover hC hCDis hCCover hCLabel hF E U P X
    ε hN hε hεMax hK hRoundSize hWinding hHReg hCross hHU hE hB hX hPairs hSupport hDeg
  let Z : Finset V := ∅
  let eq := emptyComplementEquiv V
  let c' (x : ↥Zᶜ) := c x.val
  let Q' i := (Q i).map eq.toEmbedding
  let M' (i : Fin w × Fin 4) (j : Fin r₂) :=
    (emptyComplementCellEquiv (Q i)).symm.trans
      ((M i j).trans (emptyComplementCellEquiv (Q (finRotate w i.1,i.2))))
  let e : ↥Zᶜ ↪ V := Function.Embedding.subtype _
  have hU : liftDirectedPair e e (successorCellMatchingUnion Q'
      ((finRotate w).prodCongr (Equiv.refl (Fin 4))) M') = U := by
    dsimp only [e,M',Q',eq,Z,U]
    exact walk_bank_on_emptyComplement (b := r₂) Q
      ((finRotate w).prodCongr (Equiv.refl (Fin 4))) M
  have hSize' : 3*dCount ≤ Fintype.card ↥Zᶜ := by rwa [← Fintype.card_congr eq]
  have hPositive : 0 < p*f := by
    have hf : 0 < f := Nat.mul_pos (by omega) hu
    have hp : 0 < p := by
      by_contra! hn
      replace hn := Nat.eq_zero_of_le_zero hn
      simp [hn,f,Nat.ne_of_gt hf] at hPC
    exact Nat.mul_pos hp hf
  have hCounts : r*(f*k) = (p*f)*(r*t) := by
    have he : p*t = k := hPC
    rw [← he]
    ring
  have hNoLoop (v : V) : ¬ H.Adj v v := by
    intro h
    have he := hCross v v h
    cases hj : W.shore (c v) <;> simp [hj] at he
  have hOrder : (fun i => (W.clusterOrder i).2) = parent :=
    funext W.clusterOrder_parent
  have hMode : ∃ layout : BiWalkOccurrenceLayout s (fun i => (W.clusterOrder i).2) colour d,
      ∀ x y : ↥Zᶜ, (induced H Zᶜ).Adj x y → layout.shore (c' y) = !layout.shore (c' x) := by
    obtain ⟨layout,hEq⟩ := layout_with_numbered_parent W hOrder.symm
    exact ⟨layout,fun x y h => by rw [hEq]; exact hCross x y h⟩
  have hF' (j : Fin w × Fin 4) (v : ↥Zᶜ) (hv : v ∈ Q' j) : c' v = (W.clusterOrder j.1).2 := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    rw [W.clusterOrder_parent]
    exact hParent j x hx
  obtain ⟨prepared,mark,hMark⟩ := prepare_chord_systems_from_wound_factors
    (G := G) Z hg hu ha (by omega) hm hLarge hFine hBC hCount hCountPos hSize' hPC hSlotsMin hWalkSize
    c' W.clusterOrder Q' M' C mStyle hTouch F
    (fun j => (card_map _).trans (hQ j)) hF'
    (fun i j hij => (disjoint_map _).mpr (hQDis hij))
    (fun i j j' hne x heq => hM i j j' hne _
      ((emptyComplementCellEquiv _).injective heq))
    (fun v => by
      obtain ⟨j,hj⟩ := hQCover v.val
      exact ⟨j,mem_map.mpr ⟨v.val,hj,Subtype.ext rfl⟩⟩)
    hC (fun _ => by simp [Z]) hCDis (fun v _ => hCCover v) (fun j v hv => hCLabel j v hv) hF
    H (fun _ _ _ => by simp [Z]) (fun v =>
      let hh := induced_emptyComplement_degree H v
      ⟨hh.1.trans (hHReg v.val).1,hh.2.trans (hHReg v.val).2⟩)
    hNoLoop (by rwa [hU]) (by rwa [hU]) (.inr ⟨d,colour,hMode⟩)
  obtain ⟨ready,hSame⟩ := replace_prepared_host prepared
    (congrArg (fun D => H ⊔ D ⊔ E) hU)
  have hX' (i : Fin k) : (X i).map eq.toEmbedding =
      (univ : Finset ↥Zᶜ).filter (fun v => c' v = i) := by
    ext v
    simp only [mem_filter,mem_map,mem_univ,true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (mem_filter.mp hx).2
    · intro hv
      exact ⟨v.val,mem_filter.mpr ⟨mem_univ _,hv⟩,Subtype.ext rfl⟩
  have hPair (j : Fin k) : IsSuperregularPair (induced Base Zᶜ) ε ρ
      ((univ : Finset ↥Zᶜ).filter (fun v => c' v = j))
      ((univ : Finset ↥Zᶜ).filter (fun v => c' v = s j)) := by
    rw [← hX',← hX']
    exact superregular_induced_emptyComplement _ _ _ _ _ (hPairs j)
  obtain ⟨g₀,hg₀⟩ : ∃ j, g = j+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  obtain ⟨u₀,hu₀⟩ : ∃ j, u = j+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  subst g
  subst u
  obtain ⟨cycles,hHamilton,hApart,hAll,hLe,_,hKeep,hRes,hResSupport,hResDeg⟩ :=
    hComplete (n := f*n+((g₀+1)*u₀+g₀)) Base H U E Z c' r f (p*f) r₁ r₂ (r*t) m K ε ready hN hε hεMax hK
      hRoundSize hWinding hPositive hCounts
      (fun i => by
        change ((univ : Finset ↥Zᶜ).filter (fun v => c' v = i)).card = m
        rw [←hX',card_map]
        exact hX i) hPair hB
      (fun x y h => ⟨eq x,eq y,rfl,rfl,hSupport x y h⟩)
      (fun v => by simpa [Z] using hDeg v)
  refine ⟨cycles,hHamilton,hApart,hAll,hLe,⟨mark.trans finProdFinEquiv,?_⟩,?_,?_⟩
  · intro a
    have h := hKeep (mark a)
    rw [hSame] at h
    exact (hMark a).trans h
  · intro x y h
    obtain ⟨u,v,rfl,rfl,hv⟩ := hResSupport x y (hRes.symm ▸ h)
    exact hv
  · intro v
    simpa [Z,hRes] using hResDeg v

end OverfullWork.ChenShan.ExpandedCycleVisit
