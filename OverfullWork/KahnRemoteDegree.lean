module

public import OverfullWork.KahnRemoteRound
public import OverfullWork.KahnRoundExpectation
public import OverfullWork.KahnSpatialMixing

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

section OneColor

variable {E : Type*} [DecidableEq E]

private theorem delete_fixed_mem {conflict : E → E → Prop} {U F B M : Finset E}
    (hM : M ∈ matchings conflict U) (hFM : F ⊆ M) (hBM : Disjoint B M) :
    M \ F ∈ matchings conflict (residual conflict (U \ B) F) := by
  obtain ⟨hMU,hPair⟩ := mem_matchings.mp hM
  refine mem_matchings.mpr ⟨?_,hPair.mono sdiff_subset⟩
  intro e he
  obtain ⟨heM,heF⟩ := mem_sdiff.mp he
  rw [residual,mem_filter]
  exact ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hMU heM,fun heB => disjoint_left.mp hBM heB heM⟩,heF⟩,
    fun f hf => hPair (hFM hf) heM (fun h => heF (h ▸ hf))⟩

/-- Remove the forced remote edges after conditioning. On outcomes
outside the conditioning event this map can return the empty matching. -/
private noncomputable def unfixedMatching (conflict : E → E → Prop) (U F B : Finset E)
    (m : ↥(matchings conflict U)) : ↥(matchings conflict (residual conflict (U \ B) F)) :=
  if h : F ⊆ m.val ∧ Disjoint B m.val then ⟨m.val \ F,delete_fixed_mem m.prop h.1 h.2⟩
  else ⟨∅,by simp [matchings]⟩

private theorem conditioned_color_mass_map {conflict : E → E → Prop}
    (hSymm : Std.Symm conflict) (a : E → ℝ)
    (U F B : Finset E) (hF : F ∈ matchings conflict (U \ B)) (hWeight : 0 < weight a F) :
    let P := fun m : ↥(matchings conflict U) => F ⊆ m.val ∧ Disjoint B m.val
    let p := fun m : ↥(matchings conflict U) =>
      (if P m then weight a m.val else 0) / (∑ n : ↥(matchings conflict U),
        if P n then weight a n.val else 0)
    ∀ b : ↥(matchings conflict (residual conflict (U \ B) F)),
      (∑ m : ↥(matchings conflict U), if unfixedMatching conflict U F B m = b then p m else 0) =
        weight a b.val / partition conflict a (residual conflict (U \ B) F) := by
  intro P p b
  have hNum (m : ↥(matchings conflict U)) :
      (if unfixedMatching conflict U F B m = b then p m else 0) =
        (if P m then weight a m.val*(if m.val \ F = b.val then 1 else 0) else 0) /
          (∑ n : ↥(matchings conflict U), if P n then weight a n.val else 0) := by
    by_cases hm : P m
    · have hEq : unfixedMatching conflict U F B m = b ↔ m.val \ F = b.val := by
        change F ⊆ m.val ∧ Disjoint B m.val at hm
        rw [unfixedMatching,dite_eq_left hm,Subtype.mk_eq_mk]
      by_cases h : m.val \ F = b.val <;> simp [p,hm,hEq,h]
    · simp [p,hm]
  simp_rw [hNum]
  have hSum (X : Finset E → ℝ) :
      (∑ m : ↥(matchings conflict U), if P m then X m.val else 0) =
        ∑ m ∈ (matchings conflict U).filter (fun m => F ⊆ m ∧ Disjoint B m), X m := by
    change (∑ m ∈ (matchings conflict U).attach, if P m then X m.val else 0) = _
    dsimp only [P]
    rw [sum_attach (matchings conflict U) (fun m => if F ⊆ m ∧ Disjoint B m then X m else 0),← sum_filter]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,hSum (weight a),hSum (fun m => weight a m*(if m \ F = b.val then 1 else 0)),
    ← div_eq_mul_inv,← div_eq_mul_inv]
  rw [conditional_matching_observable_eq_residual hSymm a hF hWeight
    (fun m => if m = b.val then 1 else 0)]
  congr 1
  rw [sum_eq_single b.val]
  · simp
  · intro c _ hc
    simp [hc]
  · exact fun h => (h b.prop).elim

/-- Fixing a present/absent pattern independently in each color
gives the independent hard-core law on the unfixed matchings.
The test can depend jointly on all colors. -/
theorem conditioned_matching_product_eq_residual {C : Type*} [Fintype C] [DecidableEq C]
    {conflict : E → E → Prop} (hSymm : Std.Symm conflict)
    (U F B : C → Finset E) (a : C → E → ℝ) (ha : ∀ c e, 0 ≤ a c e)
    (hF : ∀ c, F c ∈ matchings conflict (U c \ B c))
    (hWeight : ∀ c, 0 < weight (a c) (F c)) (X : (C → Finset E) → ℝ) :
    let A := fun c => ↥(matchings conflict (U c))
    let W := fun c => residual conflict (U c \ B c) (F c)
    let P := fun (c : C) (x : A c) => F c ⊆ x.val ∧ Disjoint (B c) x.val
    let q := fun (c : C) (x : A c) => weight (a c) x.val
    (∑ x : ∀ c, A c, if ∀ c, P c (x c)
        then (∏ c, q c (x c))*X (fun c => (x c).val \ F c) else 0) /
      (∑ x : ∀ c, A c, if ∀ c, P c (x c) then ∏ c, q c (x c) else 0) =
      productMean (fun (c : C) (x : ↥(matchings conflict (W c))) =>
        weight (a c) x.val / partition conflict (a c) (W c))
        (fun x => X (fun c => (x c).val)) := by
  intro A W P q
  let p (c : C) (x : A c) :=
    (if P c x then q c x else 0) / ∑ y, if P c y then q c y else 0
  let f (c : C) (x : A c) := unfixedMatching conflict (U c) (F c) (B c) x
  have hMass (c : C) : 0 < ∑ x, if P c x then q c x else 0 := by
    let x : A c :=
      ⟨F c,mem_matchings.mpr ⟨(mem_matchings.mp (hF c)).1.trans sdiff_subset,(mem_matchings.mp (hF c)).2⟩⟩
    have hx : P c x :=
      ⟨Subset.rfl,Finset.disjoint_left.mpr fun e he h => (mem_sdiff.mp ((mem_matchings.mp (hF c)).1 h)).2 he⟩
    have h := single_le_sum (s := univ) (f := fun y => if P c y then q c y else 0)
      (fun y _ => by split <;> first | exact prod_nonneg (fun e _ => ha c e) | exact le_rfl) (mem_univ x)
    rw [ite_eq_left hx] at h
    exact (hWeight c).trans_le h
  let Y (y : ∀ c, ↥(matchings conflict (W c))) := X (fun c => (y c).val)
  have hNum :
      (∑ x : ∀ c, A c, if ∀ c, P c (x c)
        then (∏ c, q c (x c))*X (fun c => (x c).val \ F c) else 0) =
        ∑ x : ∀ c, A c, if ∀ c, P c (x c)
          then (∏ c, q c (x c))*Y (fun c => f c (x c)) else 0 := by
    apply sum_congr rfl
    intro x _
    split
    next hx =>
      congr 2
      funext c
      change _ = (unfixedMatching conflict (U c) (F c) (B c) (x c)).val
      rw [unfixedMatching,dite_eq_left (hx c)]
    next => rfl
  rw [hNum]
  have hExpect := (product_condition_on_restrictions q P hMass).2.2 (fun x => Y (fun c => f c (x c)))
  rw [← hExpect,productMean_map p f Y]
  have hMap (c : C) (y : ↥(matchings conflict (W c))) :
      (∑ x, if f c x = y then p c x else 0) =
        weight (a c) y.val / partition conflict (a c) (W c) :=
    conditioned_color_mass_map hSymm (a c) (U c) (F c) (B c) (hF c) (hWeight c) y
  simp_rw [hMap]
  rfl

end OneColor

section Round

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]

noncomputable def residualPalette (G : SimpleGraph V) (U : Finset G.edgeSet)
    (L : G.edgeSet → Finset C) (F B : C → Finset G.edgeSet) (e : G.edgeSet) : Finset C :=
  univ.filter fun c => e ∈ residual (edgeConflict G) ((U.filter fun f => c ∈ L f) \ B c) (F c)

theorem residualPalette_support (G : SimpleGraph V) (U : Finset G.edgeSet)
    (L : G.edgeSet → Finset C) (F B : C → Finset G.edgeSet) (c : C) :
    U.filter (fun e => c ∈ residualPalette G U L F B e) =
      residual (edgeConflict G) ((U.filter fun f => c ∈ L f) \ B c) (F c) := by
  ext e
  simp only [mem_filter,residualPalette,mem_univ,true_and]
  exact ⟨And.right,fun he => ⟨((mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp
    (mem_filter.mp he).1).1).1).1),he⟩⟩

/-- The residual degree can be computed from the independent hard-core
laws after fixing all sampled edges on the prescribed distant region.
The formula applies to any test of that degree, including its tail event. -/
theorem conditioned_residualDegree_eq_product (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (a : C → G.edgeSet → ℝ) (ha : ∀ c e, 0 ≤ a c e) (v : V)
    (F B : C → Finset G.edgeSet)
    (hF : ∀ c, F c ∈ matchings (edgeConflict G) ((U.filter fun e => c ∈ L e) \ B c))
    (hWeight : ∀ c, 0 < weight (a c) (F c))
    (hFar : ∀ c e, e ∈ F c → v ∉ e.val) (test : ℝ → ℝ) :
    let P := fun (x : RoundOutcome G U L) => ∀ c, F c ⊆ (x c).val ∧ Disjoint (B c) (x c).val
    let degree := fun (x : RoundOutcome G U L) =>
      residualDegree G (edgesAfterRound U (fun c => (x c).val)) v
    let L' := residualPalette G U L F B
    (∑ x, if P x then roundOutcomeMass G U L a x * test (degree x) else 0) /
      (∑ x, if P x then roundOutcomeMass G U L a x else 0) =
      ∑ y : RoundOutcome G U L', roundOutcomeMass G U L' a y *
        test (residualDegree G (edgesAfterRound U (fun c => (y c).val)) v) := by
  intro P degree L'
  let S := fun c : C => U.filter (fun e => c ∈ L e)
  let P₀ := fun (c : C) (m : ↥(matchings (edgeConflict G) (S c))) =>
    F c ⊆ m.val ∧ Disjoint (B c) m.val
  let q := fun (c : C) (m : ↥(matchings (edgeConflict G) (S c))) => weight (a c) m.val
  let p := fun (c : C) (m : ↥(matchings (edgeConflict G) (S c))) =>
    (if P₀ c m then q c m else 0) / (∑ n, if P₀ c n then q c n else 0)
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ t => t.symm⟩
  have hMass (c : C) : 0 < ∑ m, if P₀ c m then q c m else 0 := by
    let m : ↥(matchings (edgeConflict G) (S c)) :=
      ⟨F c,mem_matchings.mpr ⟨(mem_matchings.mp (hF c)).1.trans sdiff_subset,(mem_matchings.mp (hF c)).2⟩⟩
    have hm : P₀ c m := ⟨Subset.rfl,disjoint_left.mpr fun e heB heF =>
      (mem_sdiff.mp ((mem_matchings.mp (hF c)).1 heF)).2 heB⟩
    have hAdd := single_le_sum (s := univ) (f := fun n => if P₀ c n then q c n else 0)
      (fun n _ => by split <;> first | exact prod_nonneg (fun e _ => ha c e) | exact le_rfl) (mem_univ m)
    rw [ite_eq_left hm] at hAdd
    exact (hWeight c).trans_le hAdd
  have hS (c : C) : U.filter (fun e => c ∈ L' e) =
      residual (edgeConflict G) (S c \ B c) (F c) := residualPalette_support G U L F B c
  let f (c : C) (m : ↥(matchings (edgeConflict G) (S c))) :
      ↥(matchings (edgeConflict G) (U.filter fun e => c ∈ L' e)) :=
    ⟨(unfixedMatching (edgeConflict G) (S c) (F c) (B c) m).val,
      by rw [hS c]; exact (unfixedMatching (edgeConflict G) (S c) (F c) (B c) m).prop⟩
  let X (y : RoundOutcome G U L') :=
    test (residualDegree G (edgesAfterRound U (fun c => (y c).val)) v)
  have hDegree (x : RoundOutcome G U L) (hx : P x) : test (degree x) = X (fun c => f c (x c)) := by
    have hVal (c : C) : (f c (x c)).val = (x c).val \ F c := by
      change (unfixedMatching (edgeConflict G) (S c) (F c) (B c) (x c)).val = _
      rw [unfixedMatching,dite_eq_left (hx c)]
    have hEdges : (edgesAfterRound U (fun c => (x c).val)).filter (fun e => v ∈ e.val) =
        (edgesAfterRound U (fun c => (f c (x c)).val)).filter (fun e => v ∈ e.val) := by
      ext e
      simp only [edgesAfterRound,mem_filter,mem_sdiff,mem_biUnion,mem_univ,true_and,not_exists,hVal]
      constructor
      · rintro ⟨⟨he,hx'⟩,hv⟩
        exact ⟨⟨he,fun c hc => hx' c hc.1⟩,hv⟩
      · rintro ⟨⟨he,hx'⟩,hv⟩
        exact ⟨⟨he,fun c hc => hx' c ⟨hc,fun hf => hFar c e hf hv⟩⟩,hv⟩
    dsimp only [degree,X,residualDegree]
    rw [hEdges]
  have hFixed (c : C) (b : ↥(matchings (edgeConflict G) (U.filter fun e => c ∈ L' e))) :
      (∑ m, if f c m = b then p c m else 0) = colorMatchingMass G U L' a c b := by
    let b' : ↥(matchings (edgeConflict G) (residual (edgeConflict G) (S c \ B c) (F c))) :=
      ⟨b.val,by rw [← hS c]; exact b.prop⟩
    have hEq (m : ↥(matchings (edgeConflict G) (S c))) :
        f c m = b ↔ unfixedMatching (edgeConflict G) (S c) (F c) (B c) m = b' := by
      rw [Subtype.ext_iff,Subtype.ext_iff]
    simp_rw [hEq]
    rw [conditioned_color_mass_map hSymm (a c) (S c) (F c) (B c) (hF c) (hWeight c) b']
    unfold colorMatchingMass
    exact congrArg (fun z : ℝ => weight (a c) b.val / z)
      (congrArg (partition (edgeConflict G) (a c)) (hS c).symm)
  let Z := ∏ c : C, partition (edgeConflict G) (a c) (S c)
  have hZ : 0 < Z := prod_pos fun c _ => partition_pos _ _ _ (ha c)
  have hRound (x : RoundOutcome G U L) : roundOutcomeMass G U L a x = (∏ c, q c (x c))/Z := by
    exact prod_div_distrib (fun c => q c (x c)) (fun c => partition (edgeConflict G) (a c) (S c))
  have hFactor (Y : RoundOutcome G U L → ℝ) :
      (∑ x, if P x then roundOutcomeMass G U L a x * Y x else 0) =
        (∑ x, if P x then (∏ c, q c (x c))*Y x else 0)/Z := by
    simp only [hRound,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro x _
    split <;> ring
  have hDen : (∑ x, if P x then roundOutcomeMass G U L a x else 0) =
      (∑ x, if P x then ∏ c, q c (x c) else 0)/Z := by
    simpa only [mul_one] using hFactor (fun _ => 1)
  rw [hFactor,hDen,div_div_div_cancel_right₀ hZ.ne']
  have hNum : (∑ x, if P x then (∏ c, q c (x c))*test (degree x) else 0) =
      ∑ x, if P x then (∏ c, q c (x c))*X (fun c => f c (x c)) else 0 := by
    apply sum_congr rfl
    intro x _
    split
    next hx => rw [hDegree x hx]
    next => rfl
  rw [hNum]
  have hExpect := (product_condition_on_restrictions q P₀ hMass).2.2
    (fun x => X (fun c => f c (x c)))
  change _ / (∑ x : RoundOutcome G U L, if ∀ c, P₀ c (x c) then ∏ c, q c (x c) else 0) = _
  rw [← hExpect,productMean_map p f X]
  simp_rw [hFixed]
  rfl

universe u v

/-- Vertex part of Kahn's Lemma 6.3 for a simple host. All marginal
and degree assumptions refer to the round before the remote information
was fixed. The exponential tail is uniform over the fixed pattern. -/
theorem residual_degree_excess_conditioned_on_remote
    (K ξ : ℝ) (hK : 0 < K) (hξ : 0 < ξ) :
    ∃ r : ℕ, ∀ (V : Type u) (C : Type v) [DecidableEq V] [Fintype C] [DecidableEq C]
      (G : SimpleGraph V) (U : Finset G.edgeSet) (L : G.edgeSet → Finset C) (a : C → G.edgeSet → ℝ)
      (v : V) (F B : C → Finset G.edgeSet) (D l : ℝ),
      (∀ c e, 0 ≤ a c e) → 0 < D → 0 ≤ l → l ≤ 4*(Real.exp (2*ξ)*D) →
      (∀ c e, e ∈ U → c ∈ L e → a c e ≤ K/D) →
      (∀ x, residualDegree G U x ≤ D) →
      (∀ c, F c ∈ matchings (edgeConflict G) ((U.filter fun e => c ∈ L e) \ B c)) →
      (∀ c, 0 < weight (a c) (F c)) →
      (∀ e ∈ U, v ∈ e.val → ∀ w ∈ e.val, ∀ c, RemoteFrom G w (r+1) (F c ∪ B c)) →
      (∀ e ∈ U, v ∈ e.val →
        Real.exp (-ξ) ≤ marginalMass G U L a e ∧ marginalMass G U L a e ≤ Real.exp ξ) →
      let P := fun (x : RoundOutcome G U L) => ∀ c, F c ⊆ (x c).val ∧ Disjoint (B c) (x c).val
      let threshold := Real.exp (-Real.exp (-2*ξ))*residualDegree G U v + l
      (∑ x, if P x then roundOutcomeMass G U L a x *
          (if threshold ≤ residualDegree G (edgesAfterRound U (fun c => (x c).val)) v
            then 1 else 0) else 0) /
        (∑ x, if P x then roundOutcomeMass G U L a x else 0) ≤
        2*Real.exp (-l^2/(8*(Real.exp (2*ξ)*D))) := by
  obtain ⟨r,hr⟩ := exists_spatial_mixing_radius K ξ hK hξ
  refine ⟨r,?_⟩
  intro V C _ _ _ G U L a v F B D l ha hD hl hlD hCap hDegree hF hWeight hRemote hMass P threshold
  let W := residualPalette G U L F B
  let S := fun c : C => U.filter (fun e => c ∈ L e)
  have hInc (c : C) : IncidentActivityBound G (a c) (S c) K := by
    apply incidentActivityBound_of_round_caps G (a c) (S c) K D hK.le hD
    · intro e he
      exact hCap c e (mem_filter.mp he).1 (mem_filter.mp he).2
    · intro w
      exact (Nat.cast_le.mpr (card_le_card
        (filter_subset_filter _ (filter_subset _ _) :
          (S c).filter (fun f => w ∈ f.val) ⊆ U.filter (fun f => w ∈ f.val)))).trans (hDegree w)
  have hFar (c : C) (e : G.edgeSet) (he : e ∈ F c) : v ∉ e.val := by
    intro hv
    have heU := (mem_filter.mp (mem_sdiff.mp ((mem_matchings.mp (hF c)).1 he)).1).1
    have h := hRemote e heU hv v hv c e (mem_union_left _ he) v hv
    simp at h
  have hLocal (e : G.edgeSet) (he : e ∈ U) (hv : v ∈ e.val) :
      Real.exp (-2*ξ) ≤ marginalMass G U W a e ∧
        marginalMass G U W a e ≤ Real.exp (2*ξ) := by
    have hn (c : C) (f : G.edgeSet) (hf : f ∈ F c ∪ B c) : ¬ edgeConflict G f e := by
      rintro ⟨w,hw,hw'⟩
      have h := hRemote e he hv w hw' c f hf w hw
      simp at h
    have hNotF (c : C) : e ∉ F c := fun h => hn c e (mem_union_left _ h) ⟨v,hv,hv⟩
    have hNotB (c : C) : e ∉ B c := fun h => hn c e (mem_union_right _ h) ⟨v,hv,hv⟩
    have hPalette : W e = L e := by
      ext c
      simp only [W,residualPalette,residual,mem_filter,mem_univ,true_and,mem_sdiff,hNotF,hNotB,he,not_false_eq_true,and_true]
      exact ⟨And.left,fun hc => ⟨hc,fun f hf => hn c f (mem_union_left _ hf)⟩⟩
    have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ t => t.symm⟩
    have hComparison := marginalMass_comparison_of_remote G U L a ha K hK.le r e he F B
      (fun c _ => hInc c) (fun c _ => hF c) (fun c _ => hWeight c)
      (fun c _ w hw => hRemote e he hv w hw c)
    let pCond (c : C) : ℝ :=
      (∑ M ∈ (matchings (edgeConflict G) (S c \ B c)).filter
        (fun M => F c ⊆ M ∧ e ∈ M),weight (a c) M) /
      (∑ M ∈ (matchings (edgeConflict G) (S c \ B c)).filter
        (fun M => F c ⊆ M),weight (a c) M)
    have hEq (c : C) : pCond c = marginal (edgeConflict G) (a c) (U.filter fun f => c ∈ W f) e := by
      rw [residualPalette_support G U L F B c]
      exact conditional_marginal_eq_residual hSymm (a c) (hF c) (hWeight c) (hNotF c)
    let factor := (1+K*(K/(1+K))^r)^2
    have hComparison' : marginalMass G U L a e ≤ factor * (∑ c ∈ L e, pCond c) ∧
        (∑ c ∈ L e, pCond c) ≤ factor*marginalMass G U L a e := hComparison
    simp_rw [hEq] at hComparison'
    have hSum : (∑ c ∈ L e, marginal (edgeConflict G) (a c) (U.filter fun f => c ∈ W f) e) =
        marginalMass G U W a e := by unfold marginalMass; rw [hPalette]
    rw [hSum] at hComparison'
    have hNonneg (T : G.edgeSet → Finset C) : 0 ≤ marginalMass G U T a e :=
      sum_nonneg fun c _ => div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun f _ => ha c f)
        (partition_pos _ _ _ (ha c)).le
    have hLower := (hMass e he hv).1.trans
      (hComparison'.1.trans (mul_le_mul_of_nonneg_right hr (hNonneg W)))
    have hUpper := hComparison'.2.trans (mul_le_mul hr (hMass e he hv).2 (hNonneg L) (Real.exp_pos ξ).le)
    constructor
    · have h : Real.exp (-ξ) / Real.exp ξ ≤ marginalMass G U W a e :=
        (div_le_iff₀ (Real.exp_pos ξ)).mpr (mul_comm (Real.exp ξ) _ ▸ hLower)
      rwa [← Real.exp_sub,show -ξ-ξ = -2*ξ by ring] at h
    · simpa only [← Real.exp_add,two_mul] using hUpper
  rw [conditioned_residualDegree_eq_product G U L a ha v F B hF hWeight hFar
    (fun d => if threshold ≤ d then 1 else 0)]
  simpa only [threshold,mul_ite,mul_one,mul_zero] using
    residual_degree_excess_probability_of_incident G U W a ha v
      (Real.exp (-2*ξ)) (Real.exp (2*ξ)) (Real.exp (2*ξ)*D) l
      (mul_pos (Real.exp_pos _) hD) hl hlD hLocal
      (mul_le_mul_of_nonneg_left (hDegree v) (Real.exp_pos _).le)

/-- The degree statistic has the same conditional law if the actual
remote assignments are recorded along with the remote sampled colors.
An explicit witness supplies the equivalence between the remote sampled
sets and the present/absent matching specification. -/
theorem conditioned_residualDegree_eq_product_with_assignments (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (a : C → G.edgeSet → ℝ) (ha : ∀ c e, 0 ≤ a c e) (v : V)
    (F B : C → Finset G.edgeSet)
    (hF : ∀ c, F c ∈ matchings (edgeConflict G) ((U.filter fun e => c ∈ L e) \ B c))
    (hWeight : ∀ c, 0 < weight (a c) (F c))
    (hFar : ∀ c e, e ∈ F c → v ∉ e.val)
    (R : Finset ↥U) (remoteSample : ↥U → Finset C) (t : ↥U → Option C)
    (hTie : (∏ i ∈ R, uniformAssignmentMass (remoteSample i) (t i)) ≠ 0)
    (test : ℝ → ℝ) :
    let sample := fun (x : RoundOutcome G U L) (e : ↥U) => univ.filter (fun c => e.val ∈ (x c).val)
    let P := fun (x : RoundOutcome G U L) => ∀ c, F c ⊆ (x c).val ∧ Disjoint (B c) (x c).val
    (∀ x, P x ↔ ∀ i ∈ R, sample x i = remoteSample i) →
    let Q := fun (x : RoundOutcome G U L) (y : ↥U → Option C) =>
      (∀ i ∈ R, sample x i = remoteSample i) ∧ (∀ i ∈ R, y i = t i)
    let mass := fun (x : RoundOutcome G U L) (y : ↥U → Option C) =>
      roundOutcomeMass G U L a x * ∏ i, uniformAssignmentMass (sample x i) (y i)
    let degree := fun (x : RoundOutcome G U L) =>
      residualDegree G (edgesAfterRound U (fun c => (x c).val)) v
    let L' := residualPalette G U L F B
    (∑ x, ∑ y, if Q x y then mass x y * test (degree x) else 0) /
      (∑ x, ∑ y, if Q x y then mass x y else 0) =
      ∑ y : RoundOutcome G U L', roundOutcomeMass G U L' a y *
        test (residualDegree G (edgesAfterRound U (fun c => (y c).val)) v) := by
  intro sample P hPattern Q mass degree L'
  have hCancel := remote_assignment_cancels (roundOutcomeMass G U L a)
    (fun x => test (degree x)) sample P R ∅ (disjoint_empty_right _) remoteSample t
    (fun x hx => (hPattern x).mp hx) hTie
  have hCondition := conditioned_residualDegree_eq_product G U L a ha v F B hF hWeight hFar test
  have hCancel' : (∑ x, ∑ y, if P x ∧ (∀ i ∈ R, y i = t i)
        then mass x y * test (degree x) else 0) /
      (∑ x, ∑ y, if P x ∧ (∀ i ∈ R, y i = t i) then mass x y else 0) =
      (∑ x, if P x then roundOutcomeMass G U L a x * test (degree x) else 0) /
        (∑ x, if P x then roundOutcomeMass G U L a x else 0) := by
    simpa only [mass,notMem_empty,false_implies,implies_true,and_true,
      prod_empty,mul_one] using hCancel
  change (∑ x, ∑ y, if Q x y then mass x y * test (degree x) else 0) /
    (∑ x, ∑ y, if Q x y then mass x y else 0) = _
  calc
    _ = (∑ x, if P x then roundOutcomeMass G U L a x * test (degree x) else 0) /
        (∑ x, if P x then roundOutcomeMass G U L a x else 0) := by
          simpa only [Q,hPattern] using hCancel'
    _ = _ := hCondition

end Round

end OverfullWork.Kahn
