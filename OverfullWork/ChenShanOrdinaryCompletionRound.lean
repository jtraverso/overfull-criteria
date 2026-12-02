module

public import OverfullWork.ChenShanOrdinaryRoundCompletion
public import OverfullWork.ChenShanOrdinaryRepairIncidences

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u

/-- Complete a single input matching in Lemma 5.13. A covered vertex
whose internal-incidence budget has been reached retains its edge. -/
theorem exists_ordinary_exterior_completion_round (ν τ ζ : ℝ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : 0 < τ) (hτCap : τ ≤ 1/32)
    (hζ : 0 < ζ) (hτDegree : τ ≤ ζ/384) :
    ∃ (δ L : ℝ) (N : ℕ), 0 < δ ∧ 0 < L ∧
      ∀ {V : Type u} [Fintype V] (R U M : SimpleGraph V) (X Z : Finset V) (b : ℕ),
        let W := ↥((X : Set V)ᶜ)
        let Y := univ.filter fun v : V => v ∉ X ∧ M.degree v = 0
        N ≤ Fintype.card W → Even (Fintype.card W) →
        (Fintype.card V:ℝ)/2 ≤ Xᶜ.card → (X.card:ℝ) ≤ ν*(Fintype.card V:ℝ)/2 →
        U ≤ R → Disjoint M R → (∀ v, M.degree v ≤ 1) → (∀ v ∈ X, M.degree v = 0) →
        (∀ v ∈ Z, v ∉ X ∧ 0 < M.degree v) →
        2*(Z.card:ℝ) ≤ (Fintype.card W:ℝ)/2 →
        2*(Z.card:ℝ) ≤ (ν/2)*(Fintype.card W:ℝ)/2 →
        Y.card ≤ b → (b:ℝ) ≤ δ*Fintype.card W →
        (∀ v, (U.degree v:ℝ) ≤ ν*(Fintype.card V:ℝ)/2) →
        ExpandsInside R ν τ univ → (∀ v, ζ*(Fintype.card V:ℝ) ≤ R.degree v) →
        ∃ P : SimpleGraph V, P ≤ M ⊔ R ∧ Disjoint U P ∧
          (∀ v, P.degree v = if v ∈ X then 0 else 1) ∧
          (∀ v ∈ Z, (M \ P).degree v = 0) ∧
          (Nat.card (R ⊓ P).edgeSet:ℝ) ≤ L*b := by
  obtain ⟨δ,L,N,hδ,hL,hComplete⟩ := exists_ordinary_round_completion.{u}
    (ν/2) (2*τ) (ζ/2) (by positivity) (by linarith only [hντ,hτ]) (by positivity)
    (by linarith only [hτCap]) (by positivity) (by linarith only [hτDegree])
  refine ⟨δ,L,N,hδ,hL,?_⟩
  intro V _ R U M X Z b W Y hN hEven hHalf hX hUR hSeparate hM hAvoid hZ hZHalf hZLoss
    hHoles hb hLoss hRob hMin
  let F := ((M ⊔ R) \ (R ⊔ U)).induce ((X : Set V)ᶜ)
  let e : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hF (x y : W) : F.Adj x y ↔ M.Adj x.val y.val := by
    change ((M.Adj x.val y.val ∨ R.Adj x.val y.val) ∧
      ¬(R.Adj x.val y.val ∨ U.Adj x.val y.val)) ↔ M.Adj x.val y.val
    constructor
    · exact fun h => h.1.resolve_right (fun hr => h.2 (Or.inl hr))
    · intro hm
      have hr := SimpleGraph.disjoint_left.mp hSeparate x.val y.val hm
      exact ⟨Or.inl hm,fun h => h.elim hr (fun hu => hr (hUR hu))⟩
  have hActive {x y : V} (h : M.Adj x y) : x ∉ X :=
    fun hx => (Nat.ne_of_gt ((M.degree_pos_iff_exists_adj x).mpr ⟨y,h⟩)) (hAvoid x hx)
  let A : F.Subgraph :=
    { verts := {x | 0 < M.degree x.val}
      Adj := F.Adj
      adj_sub := fun h => h
      edge_vert := fun {x _} h => (M.degree_pos_iff_exists_adj x.val).mpr ⟨_,(hF _ _).mp h⟩
      symm := F.symm }
  have hAM : A.IsMatching := by
    intro x hx
    obtain ⟨y,hy⟩ := (M.degree_pos_iff_exists_adj x.val).mp hx
    let z : W := ⟨y,hActive hy.symm⟩
    refine ⟨z,(hF x z).mpr hy,?_⟩
    intro w hw
    apply Subtype.ext
    have he : (M.neighborFinset x.val).card ≤ 1 := hM x.val
    exact Finset.card_le_one.mp he _ ((M.mem_neighborFinset _ _).mpr ((hF x w).mp hw)) _
      ((M.mem_neighborFinset _ _).mpr hy)
  let Zw := univ.filter fun v : W => v.val ∈ Z
  have hZimage : Zw.map e = Z := by
    ext v
    exact ⟨fun h => by
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hx).2,
      fun h => mem_map.mpr ⟨⟨v,(hZ v h).1⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩⟩
  have hZcard : Zw.card = Z.card := by simpa using congrArg Finset.card hZimage
  let Yw := univ.filter fun v : W => M.degree v.val = 0
  have hYimage : Yw.map e = Y := by
    ext v
    exact ⟨fun h => by
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,x.property,(mem_filter.mp hx).2⟩,
      fun h => by
        have hv := (mem_filter.mp h).2
        exact mem_map.mpr ⟨⟨v,hv.1⟩,mem_filter.mpr ⟨mem_univ _,hv.2⟩,rfl⟩⟩
  have hYcard : A.vertsᶜ.ncard = Y.card := by
    have hset : (Yw : Set W) = A.vertsᶜ := by
      ext v
      rw [Finset.mem_coe,mem_filter]
      change (v ∈ univ ∧ M.degree v.val = 0) ↔ ¬ 0 < M.degree v.val
      simp
    rw [← hset,Set.ncard_coe_finset]
    simpa using congrArg Finset.card hYimage
  have hDel (v : V) : ((R \ (R \ U)).degree v:ℝ) ≤ ν*(Fintype.card V:ℝ)/2 := by
    have hSub : R \ (R \ U) ≤ U := by
      intro x y h
      by_contra hu
      exact h.2 ⟨h.1,hu⟩
    have hd := card_le_card (show (R \ (R \ U)).neighborFinset v ⊆ U.neighborFinset v by
      intro x hx
      exact (U.mem_neighborFinset _ _).mpr (hSub (((R \ (R \ U)).mem_neighborFinset _ _).mp hx)))
    exact (by exact_mod_cast hd : ((R \ (R \ U)).degree v:ℝ) ≤ U.degree v).trans (hLoss v)
  obtain ⟨hHR,hHD⟩ := ordinary_reserve_induce_complement_after_deletion R (R \ U) X ν τ ζ
    hν.le hτ.le (by linarith only [hτCap]) (by linarith only [hντ,hτDegree,hζ])
    hHalf hX hDel hRob hMin
  obtain ⟨P,hP,hDis,hDegree,hProtect,hEdges⟩ := hComplete (M ⊔ R) R U X A Zw b le_sup_right
    hN hEven hAM (fun v hv => (hZ _ (mem_filter.mp hv).2).2)
    (by rwa [hZcard]) (by rwa [hZcard]) (hYcard.trans_le hHoles) hb hHR hHD
  have hDegree' (v : V) : P.degree v = if v ∈ X then 0 else 1 := by
    simpa only [ncard_neighborSet] using hDegree v
  refine ⟨P,hP,hDis,hDegree',?_,hEdges⟩
  intro v hv
  have hZero : (R ⊓ P).degree v = 0 := by
    by_contra! h
    obtain ⟨w,hw⟩ := ((R ⊓ P).degree_pos_iff_exists_adj v).mp (Nat.pos_of_ne_zero h)
    let x : W := ⟨v,(hZ v hv).1⟩
    exact hProtect x (mem_filter.mpr ⟨mem_univ _,hv⟩) w hw.2 hw.1
  have h := ordinary_repair_incidence_identity M P R X hSeparate hP hM hAvoid hDegree' v
  omega

end OverfullWork.ChenShan
