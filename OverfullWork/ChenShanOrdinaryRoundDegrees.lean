module

public import OverfullWork.ChenShanOrdinaryReserveDeletion
public import OverfullWork.ChenShanOrdinaryMatchingCoverage
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]

/-- The degree of an edge-disjoint union is the sum of the constituent degrees. -/
theorem degree_iSup_of_pairwise_disjoint
    (M : I → SimpleGraph V) [∀ i, DecidableRel (M i).Adj]
    (hDisjoint : Pairwise fun i j => Disjoint (M i) (M j)) (v : V) :
    (⨆ i, M i).degree v = ∑ i, (M i).degree v := by
  have hN : (⨆ i, M i).neighborFinset v = univ.biUnion (fun i => (M i).neighborFinset v) := by
    ext w
    simp only [mem_neighborFinset, iSup_adj, mem_biUnion, mem_univ, true_and]
  rw [← card_neighborFinset_eq_degree, hN, card_biUnion]
  · simp only [card_neighborFinset_eq_degree]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact SimpleGraph.disjoint_left.mp (hDisjoint hij) v w (((M i).mem_neighborFinset _ _).mp hw)
      (((M j).mem_neighborFinset _ _).mp hw')

/-- The union of the previous matchings has one edge at a vertex for
each round in which that vertex was available. -/
theorem ordinary_history_degree
    (M : I → SimpleGraph V) [∀ i, DecidableRel (M i).Adj] (S : I → Finset V)
    (hDisjoint : Pairwise fun i j => Disjoint (M i) (M j))
    (hMatching : ∀ i v, (M i).degree v = if v ∈ S i then 0 else 1)
    (v : V) :
    (⨆ i, M i).degree v + (univ.filter fun i => v ∈ S i).card = Fintype.card I := by
  rw [degree_iSup_of_pairwise_disjoint M hDisjoint, show
    (∑ i : I, (M i).degree v) = (univ.filter fun i : I => v ∉ S i).card by
      simp only [hMatching, card_filter, ite_not]]
  have h := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => v ∈ S i)
  rw [card_univ] at h
  omega

omit [DecidableEq V] in
private theorem degree_of_three_way_deletion
    (G R U : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel R.Adj] [DecidableRel U.Adj]
    (hR : R ≤ G) (hU : U ≤ G) (v : V) :
    (G \ (R ⊔ U)).degree v + R.degree v + U.degree v =
      G.degree v + (R ⊓ U).degree v := by
  simp only [degree, neighborFinset_eq_filter, card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  have hr : R.Adj v w → G.Adj v w := fun h => hR h
  have hu : U.Adj v w → G.Adj v w := fun h => hU h
  simp only [sdiff_adj, sup_adj, inf_adj]
  by_cases hg : G.Adj v w <;> by_cases h₁ : R.Adj v w <;> by_cases h₂ : U.Adj v w <;>
    simp_all

/-- Equation (3.14) with the degree correction for used reserve edges
and the loss from the next omitted vertex set. -/
theorem ordinary_round_degree_bounds
    (G R U : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel R.Adj] [DecidableRel U.Adj]
    (S : Finset V) (s : ℕ) (Δ p ε γ : ℝ)
    (hR : R ≤ G) (hU : U ≤ G)
    (hHost : ∀ v, |(G.degree v:ℝ)-Δ| ≤ ε*Fintype.card V)
    (hReserve : ∀ v, |(R.degree v:ℝ)-p*Δ| ≤ 2*ε*Fintype.card V)
    (hUsed : ∀ v, (s:ℝ)-ε*Fintype.card V ≤ (U.degree v:ℝ) ∧ U.degree v ≤ s)
    (hOmit : (S.card:ℝ) ≤ ε*Fintype.card V)
    (hRound : (s:ℝ)+1 ≤ Δ-γ*Fintype.card V)
    (hCharge : p*Δ ≤ γ*(Fintype.card V:ℝ)/2) :
    let d := (1-p)*Δ-s
    let H := G \ (R ⊔ U)
    let F := H.induce ((S : Set V)ᶜ)
    γ*(Fintype.card V:ℝ)/2 ≤ d ∧
      ∀ v : ↥((S : Set V)ᶜ),
        d-4*ε*Fintype.card V ≤ (F.degree v:ℝ) ∧
        (F.degree v:ℝ) ≤ d+4*ε*Fintype.card V+(R ⊓ U).degree v.val := by
  intro d H F
  refine ⟨by dsimp [d]; nlinarith only [hRound,hCharge],?_⟩
  intro v
  have hBalance : (H.degree v.val:ℝ)+R.degree v.val+U.degree v.val =
      (G.degree v.val:ℝ)+(R ⊓ U).degree v.val := by
    exact_mod_cast degree_of_three_way_deletion G R U hR hU v.val
  let e : ↥((S : Set V)ᶜ) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hImage : (univ : Finset ↥((S : Set V)ᶜ)).map e = Sᶜ := by
    ext x
    exact ⟨fun hx => by obtain ⟨w,_,rfl⟩ := mem_map.mp hx; exact mem_compl.mpr w.property,
      fun hx => mem_map.mpr ⟨⟨x,mem_compl.mp hx⟩,mem_univ _,rfl⟩⟩
  have hN := neighboursIn_map_induced F H e (fun _ _ => Iff.rfl) univ v
  rw [hImage,neighboursIn_eq_filter_card F,← neighborFinset_eq_filter,
    card_neighborFinset_eq_degree] at hN
  have hDegree : (F.degree v:ℝ)+(neighboursIn H S v.val:ℝ) = (H.degree v.val:ℝ) := by
    rw [← hN]
    have h := LowSetEdgePreprocessing.neighboursIn_add_compl H Sᶜ v.val
    rw [compl_compl] at h
    exact_mod_cast h
  have hLoss : (neighboursIn H S v.val:ℝ) ≤ S.card := by exact_mod_cast neighboursIn_le_card H S v.val
  obtain ⟨hGLo,hGHi⟩ := abs_le.mp (hHost v.val)
  obtain ⟨hRLo,hRHi⟩ := abs_le.mp (hReserve v.val)
  obtain ⟨hULo,hUHi⟩ := hUsed v.val
  have hUHiR : (U.degree v.val:ℝ) ≤ s := by exact_mod_cast hUHi
  constructor
  · dsimp [d]
    nlinarith only [hBalance,hDegree,hLoss,hOmit,hGLo,hRHi,hUHiR,
      Nat.cast_nonneg (α := ℝ) ((R ⊓ U).degree v.val)]
  · dsimp [d]
    nlinarith only [hBalance,hDegree,hGHi,hRLo,hULo,
      Nat.cast_nonneg (α := ℝ) (neighboursIn H S v.val)]

/-- Equation (3.14) from the actual edge-disjoint history, with the
total used reserve degree available for the Tutte estimate. -/
theorem exists_ordinary_round_matching
    (G R : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel R.Adj]
    (M : I → SimpleGraph V) [∀ i, DecidableRel (M i).Adj] (omitted : I → Finset V)
    (S : Finset V) (Δ p ε γ : ℝ) (cap k : ℕ)
    (hn : 0 < Fintype.card V) (hγ : 0 < γ) (hε : 0 ≤ ε) (hεγ : ε ≤ γ/40)
    (hMass : 1 ≤ ε*Fintype.card V)
    (hR : R ≤ G) (hMG : ∀ i, M i ≤ G)
    (hDisjoint : Pairwise fun i j => Disjoint (M i) (M j))
    (hMatching : ∀ i v, (M i).degree v = if v ∈ omitted i then 0 else 1)
    (hOmissions : ∀ v, ((univ.filter fun i => v ∈ omitted i).card:ℝ) ≤ ε*Fintype.card V)
    (hHost : ∀ v, |(G.degree v:ℝ)-Δ| ≤ ε*Fintype.card V)
    (hReserve : ∀ v, |(R.degree v:ℝ)-p*Δ| ≤ 2*ε*Fintype.card V)
    (hOmit : (S.card:ℝ) ≤ ε*Fintype.card V)
    (hRound : (Fintype.card I:ℝ)+1 ≤ Δ-γ*Fintype.card V)
    (hCharge : p*Δ ≤ γ*(Fintype.card V:ℝ)/2)
    (hEven : Even (Fintype.card ↥((S : Set V)ᶜ)+k)) :
    let U := ⨆ i, M i
    let use := fun v => (R ⊓ U).degree v
    let t := (∑ v, (use v:ℝ))
    let F := (G \ (R ⊔ U)).induce ((S : Set V)ᶜ)
    0 < cap → t < (cap:ℝ)*((2*γ/5)*(Fintype.card V:ℝ)) →
    (30/γ)*(ε*(Fintype.card V:ℝ)+t/Fintype.card V) ≤ k →
    ∃ N : F.Subgraph, N.IsMatching ∧ N.vertsᶜ.ncard ≤ k ∧
      ∀ v : ↥((S : Set V)ᶜ), cap ≤ use v.val → v ∈ N.verts := by
  intro U use t F hCap ht hk
  let n := Fintype.card V
  let s := Fintype.card I
  let d := (1-p)*Δ-s
  have hU : U ≤ G := iSup_le hMG
  have hUsed (v : V) : (s:ℝ)-ε*n ≤ (U.degree v:ℝ) ∧ U.degree v ≤ s := by
    have h := ordinary_history_degree M omitted hDisjoint hMatching v
    change U.degree v + (univ.filter fun i => v ∈ omitted i).card = s at h
    have h₀ : (U.degree v:ℝ)+((univ.filter fun i => v ∈ omitted i).card:ℝ) = s := by exact_mod_cast h
    exact ⟨by linarith only [h₀,hOmissions v],by omega⟩
  obtain ⟨hD,hBounds⟩ := ordinary_round_degree_bounds G R U S s Δ p ε γ
    hR hU hHost hReserve hUsed hOmit hRound hCharge
  have hMin : (2*γ/5)*(n:ℝ) ≤ d-4*ε*(n:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hεγ (Nat.cast_nonneg (α := ℝ) n)
    nlinarith only [hD,h]
  let W := ↥((S : Set V)ᶜ)
  let e : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hTotal (X : Finset W) : (∑ v ∈ X, (use v.val:ℝ)) ≤ t := by
    rw [← show (∑ v ∈ X.map e, (use v:ℝ)) = ∑ v ∈ X, (use v.val:ℝ) by simp [e]]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => Nat.cast_nonneg _)
  let Z : Finset W := univ.filter fun v => cap ≤ use v.val
  have hZ : (Z.card:ℝ) < (2*γ/5)*(n:ℝ) := by
    have hs : (cap:ℝ)*Z.card ≤ ∑ v ∈ Z, (use v.val:ℝ) := by
      rw [show (cap:ℝ)*(Z.card:ℝ) = ∑ _ ∈ Z, (cap:ℝ) by simp [mul_comm]]
      exact sum_le_sum (fun v hv => by exact_mod_cast (mem_filter.mp hv).2)
    have hc : (0:ℝ) < cap := by exact_mod_cast hCap
    exact (mul_lt_mul_iff_of_pos_left hc).mp ((hs.trans (hTotal Z)).trans_lt ht)
  have hUpper (X : Finset W) :
      (incidences F Xᶜ X:ℝ) ≤ (d+4*ε*(n:ℝ))*(X.card:ℝ)+t := by
    have hsum : (incidences F Xᶜ X:ℝ) ≤ ∑ v ∈ X, (F.degree v:ℝ) := by
      have h := incidences_add_compl F X Xᶜ
      rw [compl_compl,incidences_comm F X Xᶜ] at h
      have h' : incidences F Xᶜ X ≤ ∑ v ∈ X, F.degree v :=
        (Nat.le_add_right _ (incidences F X X)).trans_eq h
      exact_mod_cast h'
    refine hsum.trans ?_
    have h := sum_le_sum (s := X) (fun v _ => (hBounds v).2)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    nlinarith only [h,hTotal X]
  obtain ⟨N,hN,hSize,hCover⟩ := exists_ordinary_matching_covering_saturated F Z d ε γ t n k
    hn (Fintype.card_le_of_injective e e.injective) hγ hε (sum_nonneg fun _ _ => Nat.cast_nonneg _) hMass hMin
    (fun v => (hBounds v).1) hUpper hZ hk hEven
  exact ⟨N,hN,hSize,fun v hv => hCover (mem_filter.mpr ⟨mem_univ _,hv⟩)⟩

omit [DecidableEq V] in
theorem sum_degrees_eq_twice_natCard (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v, G.degree v) = 2*Nat.card G.edgeSet := by
  rw [G.sum_degrees_eq_twice_card_edges,G.edgeFinset_card,Nat.card_eq_fintype_card]

omit [DecidableEq V] in
/-- Adding an edge-disjoint completed round preserves the reserve cap
at each vertex protected from new reserve edges. The total incidence
budget increases by twice the number of reserve edges in the new
matching. -/
theorem ordinary_reserve_use_after_round
    (R U P : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel U.Adj] [DecidableRel P.Adj]
    (cap B : ℕ) (hDisjoint : Disjoint U P)
    (hCap : ∀ v, (R ⊓ U).degree v ≤ cap)
    (hMatch : ∀ v, P.degree v ≤ 1)
    (hProtected : ∀ v, (R ⊓ U).degree v = cap → (R ⊓ P).degree v = 0)
    (hUsed : Nat.card (R ⊓ P).edgeSet ≤ B) :
    (∀ v, (R ⊓ (U ⊔ P)).degree v ≤ cap) ∧
      (∑ v, (R ⊓ (U ⊔ P)).degree v) ≤ (∑ v, (R ⊓ U).degree v)+2*B := by
  have hDis : Disjoint (R ⊓ U) (R ⊓ P) := hDisjoint.mono inf_le_right inf_le_right
  have hDeg (v : V) : (R ⊓ (U ⊔ P)).degree v = (R ⊓ U).degree v+(R ⊓ P).degree v := by
    simp only [degree,neighborFinset_eq_filter,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    have hNo : ¬((R ⊓ U).Adj v w ∧ (R ⊓ P).Adj v w) :=
      fun h => SimpleGraph.disjoint_left.mp hDis v w h.1 h.2
    simp only [inf_adj,sup_adj] at hNo ⊢
    by_cases hR : R.Adj v w <;> by_cases hU : U.Adj v w <;> by_cases hP : P.Adj v w <;> simp_all
  constructor
  · intro v
    have hOne : (R ⊓ P).degree v ≤ 1 :=
      (card_le_card (show (R ⊓ P).neighborFinset v ⊆ P.neighborFinset v from by
        intro w hw
        exact (P.mem_neighborFinset _ _).mpr (((R ⊓ P).mem_neighborFinset _ _).mp hw).2)).trans (hMatch v)
    rw [hDeg]
    by_cases hv : (R ⊓ U).degree v = cap
    · rw [hProtected v hv,add_zero,hv]
    · have h := hCap v
      omega
  · simp only [hDeg,sum_add_distrib,sum_degrees_eq_twice_natCard (R ⊓ P)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hUsed) _

end OverfullWork.ChenShan
