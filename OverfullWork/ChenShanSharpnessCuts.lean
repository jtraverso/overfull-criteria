module

public import OverfullWork.ChenShanSharpnessGraph
public import OverfullWork.KLOSRobustComponents

@[expose] public section

namespace OverfullWork.ChenShan.PetersenSharpness

open Finset SimpleGraph OddCutDeficit KLOS PrunedCore RobustExpansion
open scoped Classical

/-- A set that splits one of the (k)-cliques crosses at least
(t(k-t)) of its edges, where (t) is the number of chosen vertices. -/
theorem sharpness_partial_clique_cut {k : ℕ} (S : Finset (SharpnessVertex k)) (i : Fin 4) :
    let T := (univ : Finset (Fin k)).filter (fun v => Sum.inl (i,v) ∈ S)
    T.card*(k-T.card) ≤ cutEdges (sharpnessGraph k) S := by
  intro T
  let e : Fin k ↪ SharpnessVertex k :=
    ⟨fun v => .inl (i,v),fun _ _ he => congrArg Prod.snd (Sum.inl.inj he)⟩
  have hInside : T.map e ⊆ S := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hv).2
  have hOutside : Tᶜ.map e ⊆ Sᶜ := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    exact mem_compl.mpr (fun he => (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _,he⟩))
  have hAll (x : SharpnessVertex k) (hx : x ∈ Tᶜ.map e) :
      neighboursIn (sharpnessGraph k) (T.map e) x = T.card := by
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
    have he : ((T.map e).filter fun y => (sharpnessGraph k).Adj (e w) y) = T.map e := by
      apply filter_eq_self.mpr
      intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      refine Or.inl ⟨rfl,?_⟩
      intro he
      change w = v at he
      exact (mem_compl.mp hw) (he.symm ▸ hv)
    rw [neighboursIn_eq_filter_card,he,card_map]
  have hLocal : incidences (sharpnessGraph k) (T.map e) (Tᶜ.map e) = T.card*(k-T.card) := by
    unfold incidences
    rw [sum_congr rfl hAll]
    simp [card_compl,Nat.mul_comm]
  rw [← hLocal,← incidences_compl_self]
  exact incidences_mono _ hInside hOutside

/-- An odd set that partially meets a clique cannot be overfull.
The complete clique gives (k-1) crossing edges and parity supplies
the last unit in the cut-deficit budget. -/
theorem sharpness_partial_clique_not_overfull {k : ℕ} (hk : 3 ≤ k) (hOddK : Odd k)
    (S : Finset (SharpnessVertex k)) (hOddS : Odd S.card) (i : Fin 4)
    (hPartial : let T := (univ : Finset (Fin k)).filter (fun v => Sum.inl (i,v) ∈ S)
      0 < T.card ∧ T.card < k) :
    internalEdges (sharpnessGraph k) S ≤ k*(S.card/2) := by
  let G := sharpnessGraph k
  let t := ((univ : Finset (Fin k)).filter (fun v => Sum.inl (i,v) ∈ S)).card
  change 0 < t ∧ t < k at hPartial
  have hCut : t*(k-t) ≤ cutEdges G S := sharpness_partial_clique_cut S i
  have hLower : k-1 ≤ t*(k-t) := by
    have hTel : (t-1+1)*(k-t-1+1) = (t-1)*(k-t-1) + (t-1) + (k-t-1) + 1 := by ring
    rw [Nat.sub_add_cancel hPartial.1,Nat.sub_add_cancel (by omega : 1 ≤ k-t)] at hTel
    omega
  have hDegree (v : SharpnessVertex k) : G.degree v ≤ k := by
    exact (G.degree_le_maxDegree v).trans_eq (sharpnessGraph_maxDegree hk)
  apply (odd_internal_bound_iff_cut_deficit G k hDegree S hOddS).mpr
  have hEq := internal_cut_deficit_identity G k hDegree S
  obtain ⟨j,hj⟩ := hOddK.mul hOddS
  obtain ⟨r,hr⟩ := hOddK
  omega

/-- When no clique is split, collapse each entire clique to its
Petersen index. Each collapsed clique has odd order, so the cut
keeps its parity. -/
theorem sharpness_whole_clique_trace {k : ℕ} (hOddK : Odd k)
    (S : Finset (SharpnessVertex k)) (hOddS : Odd S.card)
    (hWhole : ∀ i : Fin 4, (∀ v : Fin k, Sum.inl (i,v) ∈ S) ∨
       (∀ v : Fin k, Sum.inl (i,v) ∉ S)) :
    ∃ X Y : Finset Pent, 0 ∉ X ∧ (X.card+Y.card)%2 = 1 ∧
      (∀ (i : Fin 4) (v : Fin k), Sum.inl (i,v) ∈ S ↔ cliqueCenter i ∈ X) ∧
      (∀ w : Pent, Sum.inr w ∈ S ↔ w ∈ Y) := by
  let e : Fin 4 ↪ Pent := ⟨cliqueCenter,by
    intro i j h
    have he := congrArg Fin.val h
    change i.val+1 = j.val+1 at he
    exact Fin.ext (by omega)⟩
  let I := univ.filter (fun i : Fin 4 => ∀ v : Fin k, Sum.inl (i,v) ∈ S)
  let X := I.map e
  let Y := univ.filter (fun w : Pent => Sum.inr w ∈ S)
  have hX (i : Fin 4) : cliqueCenter i ∈ X ↔ i ∈ I :=
    Finset.mem_map' e
  have hI (i : Fin 4) (v : Fin k) : Sum.inl (i,v) ∈ S ↔ i ∈ I := by
    simp only [I,mem_filter,mem_univ,true_and]
    refine ⟨fun h => (hWhole i).resolve_right (fun hDis => hDis v h),fun h => h v⟩
  have hY (w : Pent) : Sum.inr w ∈ S ↔ w ∈ Y := by simp [Y]
  have hZero : (0 : Pent) ∉ X := by
    intro h
    obtain ⟨j,_,hj⟩ := mem_map.mp h
    have hj' := congrArg Fin.val hj
    change j.val+1 = 0 at hj'
    omega
  let P : Finset (SharpnessVertex k) := (I ×ˢ (univ : Finset (Fin k))).map ⟨Sum.inl,Sum.inl_injective⟩
  let Q : Finset (SharpnessVertex k) := Y.map ⟨Sum.inr,Sum.inr_injective⟩
  have hL {v : Fin 4 × Fin k} : Sum.inl v ∈ P ↔ v.1 ∈ I := by simp [P]
  have hR {w : Pent} : Sum.inr w ∈ Q ↔ w ∈ Y := by simp [Q]
  have hnL (w : Pent) : Sum.inr w ∉ P := by simp [P]
  have hnR (v : Fin 4 × Fin k) : Sum.inl v ∉ Q := by simp [Q]
  have hParts : S = P ∪ Q := by
    ext x
    cases x with
    | inl v => rw [mem_union,or_iff_left (hnR v),hL,hI]
    | inr w => rw [mem_union,or_iff_right (hnL w),hR,hY]
  have hDis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    rintro (v | w) hp hq
    · exact hnR v hq
    · exact hnL w hp
  have hCard : S.card = X.card*k+Y.card := by
    rw [hParts,card_union_of_disjoint hDis]
    simp [P,Q,X,card_product]
  have hModK : k%2 = 1 := by obtain ⟨j,hj⟩ := hOddK; omega
  have hModS : S.card%2 = 1 := by obtain ⟨j,hj⟩ := hOddS; omega
  have hParity : (X.card+Y.card)%2 = 1 := by
    rw [hCard,Nat.add_mod,Nat.mul_mod,hModK,Nat.mul_one,Nat.mod_mod,← Nat.add_mod] at hModS
    exact hModS
  exact ⟨X,Y,hZero,hParity,fun i v => (hI i v).trans (hX i).symm,hY⟩

end OverfullWork.ChenShan.PetersenSharpness
