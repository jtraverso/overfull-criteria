module

public import OverfullWork.KahnSpatialMixing

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- The expectation of a statistic under the matching law on a finite support. -/
noncomputable def matchingMean (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (U : Finset G.edgeSet) (X : Finset G.edgeSet → ℝ) : ℝ :=
  (∑ M ∈ matchings (edgeConflict G) U, weight a M * X M) /
    partition (edgeConflict G) a U

/-- Partition the matching law according to the edge, if any, meeting a
fixed vertex. This is the expectation identity underlying Kahn–Kayll §7. -/
theorem matchingMean_delete_vertex (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (U : Finset G.edgeSet) (w : V)
    (X : Finset G.edgeSet → ℝ) :
    matchingMean G a U X =
      vacancy G a U w * matchingMean G a (deleteVertexEdges G U w) X +
      ∑ e ∈ incidentEdges G U w, marginal (edgeConflict G) a U e *
        matchingMean G a (residual (edgeConflict G) U {e}) (fun M => X (insert e M)) := by
  let T := matchings (edgeConflict G) U
  let I := incidentEdges G U w
  let D := deleteVertexEdges G U w
  let g (M : Finset G.edgeSet) := weight a M * X M
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ hh => hh.symm⟩
  have hDel : matchings (edgeConflict G) D = T.filter (fun M => Disjoint I M) := by
    ext M
    simp only [T,D,mem_filter,mem_matchings]
    constructor
    · rintro ⟨hSub,hPair⟩
      refine ⟨⟨hSub.trans (filter_subset _ _),hPair⟩,?_⟩
      exact Finset.disjoint_left.mpr fun _ he hm => (mem_filter.mp (hSub hm)).2 (mem_filter.mp he).2
    · rintro ⟨⟨hSub,hPair⟩,hDis⟩
      refine ⟨fun e hm => mem_filter.mpr ⟨hSub hm,?_⟩,hPair⟩
      exact fun hw => (Finset.disjoint_left.mp hDis (mem_filter.mpr ⟨hSub hm,hw⟩)) hm
  have hSplit :
      (∑ M ∈ T, g M) = (∑ M ∈ matchings (edgeConflict G) D, g M) +
        ∑ e ∈ I, ∑ M ∈ T.filter (fun M => e ∈ M), g M := by
    rw [hDel]
    simp_rw [sum_filter]
    rw [sum_comm (s := I) (t := T),← sum_add_distrib]
    apply sum_congr rfl
    intro M hM
    by_cases hDis : Disjoint I M
    · have hZero : (∑ e ∈ I, if e ∈ M then g M else 0) = 0 := by
        exact sum_eq_zero fun e he => ite_eq_right (Finset.disjoint_left.mp hDis he)
      rw [ite_eq_left hDis,hZero,add_zero]
    · obtain ⟨e,he,hme⟩ := Finset.not_disjoint_iff.mp hDis
      rw [ite_eq_right hDis,zero_add,sum_eq_single_of_mem e he]
      · simp [hme]
      · intro f hf hne
        apply ite_eq_right
        intro hmf
        exact (mem_matchings.mp hM).2 hmf hme hne
          ⟨w,(mem_filter.mp hf).2,(mem_filter.mp he).2⟩
  have hInc (e : G.edgeSet) (he : e ∈ I) :
      (∑ M ∈ T.filter (fun M => e ∈ M), g M) /
        partition (edgeConflict G) a U =
      marginal (edgeConflict G) a U e *
        matchingMean G a (residual (edgeConflict G) U {e}) (fun M => X (insert e M)) := by
    have heU : e ∈ U := (mem_filter.mp he).1
    have hs : ({e} : Finset G.edgeSet) ∈ matchings (edgeConflict G) U :=
      mem_matchings.mpr ⟨singleton_subset_iff.mpr heU,by simp⟩
    have h := matching_observable_requiring_matching hSymm a hs X
    simp only [singleton_subset_iff,weight,prod_singleton,singleton_union] at h
    change (∑ M ∈ T.filter (fun M => e ∈ M), g M) = _ at h
    rw [h,marginal_eq_activity_mul_partition_ratio hSymm a heU,matchingMean]
    field_simp [((partition_pos _ _ _ ha).ne')]
    rfl
  change (∑ M ∈ T, g M) / _ = _
  rw [hSplit,add_div]
  congr 1
  · unfold vacancy matchingMean
    field_simp [((partition_pos _ _ _ ha).ne')]
    rfl
  · calc
      _ = ∑ e ∈ I, (∑ M ∈ T.filter (fun M => e ∈ M), g M) /
          partition (edgeConflict G) a U := by simp only [div_eq_mul_inv,sum_mul]
      _ = _ := sum_congr rfl fun e he => hInc e he

omit [DecidableEq V] in
private theorem matchingMean_congr_on_support (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (U : Finset G.edgeSet) {X Y : Finset G.edgeSet → ℝ}
    (h : ∀ M ∈ matchings (edgeConflict G) U, X M = Y M) :
    matchingMean G a U X = matchingMean G a U Y := by
  unfold matchingMean
  congr 1
  exact sum_congr rfl fun M hM => by rw [h M hM]

omit [DecidableEq V] in
private theorem matchingMean_const_add (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (U : Finset G.edgeSet) (c : ℝ) (X : Finset G.edgeSet → ℝ) :
    matchingMean G a U (fun M => c+X M) = c+matchingMean G a U X := by
  unfold matchingMean
  simp_rw [mul_add,sum_add_distrib,← sum_mul]
  rw [add_div]
  congr 1
  change partition (edgeConflict G) a U*c / partition (edgeConflict G) a U = c
  field_simp [((partition_pos _ _ _ ha).ne')]

/-- Number of marked ends of an edge, and its sum on a matching. -/
noncomputable def edgeMarks (G : SimpleGraph V) (W : Finset V) (e : G.edgeSet) : ℝ :=
  ∑ v ∈ e.val.toFinset, if v ∈ W then 1 else 0

/-- Expected number of saturated vertices in a prescribed set. -/
noncomputable def saturatedMean (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (U : Finset G.edgeSet) (W : Finset V) : ℝ :=
  matchingMean G a U (fun M => ∑ e ∈ M, edgeMarks G W e)

private theorem edgeMarks_erase (G : SimpleGraph V) (W : Finset V) (e : G.edgeSet) (w : V)
    (hw : w ∉ e.val) : edgeMarks G (W.erase w) e = edgeMarks G W e := by
  unfold edgeMarks
  apply sum_congr rfl
  intro v hv
  have hne : v ≠ w := fun h => hw (h ▸ Sym2.mem_toFinset.mp hv)
  exact if_congr (by simp [mem_erase,hne]) rfl rfl

private theorem edgeMarks_endpoints (G : SimpleGraph V) (W : Finset V) (e : G.edgeSet)
    (w : V) (hw : w ∈ e.val) :
    edgeMarks G W e = (if w ∈ W then 1 else 0) +
      (if Sym2.Mem.other hw ∈ W then 1 else 0) := by
  have hne : w ≠ Sym2.Mem.other hw := by
    have h := adj_oppositeEndpoint G e w hw
    rw [oppositeEndpoint,dite_eq_left hw] at h
    exact h.ne
  unfold edgeMarks
  have hEnds : e.val.toFinset = {w,Sym2.Mem.other hw} :=
    (congrArg Sym2.toFinset (Sym2.other_spec hw).symm).trans Sym2.toFinset_mk_eq
  have hnot : w ∉ ({Sym2.Mem.other hw} : Finset V) := fun h => hne (mem_singleton.mp h)
  rw [hEnds,sum_insert hnot,sum_singleton]

/-- The decomposition of the marked saturation mean at a vertex,
as in the proof of Kahn–Kayll Lemma 7.1. -/
theorem saturatedMean_delete_vertex (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (U : Finset G.edgeSet) (W : Finset V) (w : V) :
    let D := deleteVertexEdges G U w
    let W' := W.erase w
    saturatedMean G a U W =
      vacancy G a U w * saturatedMean G a D W' +
      ∑ e ∈ incidentEdges G U w, marginal (edgeConflict G) a U e *
        (edgeMarks G W e +
          saturatedMean G a (deleteVertexEdges G D (oppositeEndpoint G e w))
            (W'.erase (oppositeEndpoint G e w))) := by
  intro D W'
  have h0 :
      matchingMean G a D (fun M => ∑ e ∈ M, edgeMarks G W e) = saturatedMean G a D W' := by
    apply matchingMean_congr_on_support
    intro M hM
    apply sum_congr rfl
    intro e he
    exact (edgeMarks_erase G W e w (mem_filter.mp ((mem_matchings.mp hM).1 he)).2).symm
  rw [show saturatedMean G a U W = matchingMean G a U (fun M => ∑ e ∈ M, edgeMarks G W e) from rfl,
    matchingMean_delete_vertex G a ha U w,h0]
  congr 1
  apply sum_congr rfl
  intro e he
  congr 1
  have hw : w ∈ e.val := (mem_filter.mp he).2
  let u := oppositeEndpoint G e w
  have hu : u = Sym2.Mem.other hw := by simp [u,oppositeEndpoint,hw]
  have hRes : residual (edgeConflict G) U {e} = deleteVertexEdges G D u :=
    (residual_eq_delete_endpoints G U e w hw).trans (by rw [hu])
  rw [hRes]
  change _ = edgeMarks G W e +
    matchingMean G a (deleteVertexEdges G D u) (fun M => ∑ f ∈ M, edgeMarks G (W'.erase u) f)
  rw [← matchingMean_const_add G a ha _ (edgeMarks G W e)]
  apply matchingMean_congr_on_support
  intro M hM
  have hEdges := (mem_matchings.mp hM).1
  have heM : e ∉ M := fun h => (mem_filter.mp (mem_filter.mp (hEdges h)).1).2 hw
  rw [sum_insert heM]
  congr 1
  apply sum_congr rfl
  intro f hf
  have zu := (mem_filter.mp (hEdges hf)).2
  have zw := (mem_filter.mp (mem_filter.mp (hEdges hf)).1).2
  rw [edgeMarks_erase G W' f u zu,edgeMarks_erase G W f w zw]

/-- The matching either leaves the vertex free or uses exactly one
incident edge. -/
theorem vacancy_add_incident_marginals (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (U : Finset G.edgeSet) (w : V) :
    vacancy G a U w + ∑ e ∈ incidentEdges G U w, marginal (edgeConflict G) a U e = 1 := by
  have hPair : (incidentEdges G U w : Set G.edgeSet).Pairwise (edgeConflict G) := by
    intro e he f hf _
    exact ⟨w,(mem_filter.mp he).2,(mem_filter.mp hf).2⟩
  have hD : U \ incidentEdges G U w = deleteVertexEdges G U w := by
    ext e
    simp only [incidentEdges,deleteVertexEdges,mem_sdiff,mem_filter]
    tauto
  have h := avoidance_add_marginal_mass (edgeConflict G) a ha U _ hPair
  rw [hD] at h
  exact h

/-- Kahn–Kayll Lemma 7.1 for a simple graph. Deleting a marked vertex
decreases the marked saturation mean by between zero and two.
Deleting an unmarked vertex changes the mean by at most one. -/
theorem saturatedMean_delete_vertex_bounds (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (U : Finset G.edgeSet) (W : Finset V) (w : V) :
    let b : ℝ := if w ∈ W then 1 else 0
    let Δ := saturatedMean G a U W - saturatedMean G a (deleteVertexEdges G U w) (W.erase w)
    b-1 ≤ Δ ∧ Δ ≤ b+1 := by
  induction U using Finset.strongInductionOn generalizing W w with
  | _ U ih =>
    intro b Δ
    let D := deleteVertexEdges G U w
    let I := incidentEdges G U w
    let W' := W.erase w
    let p := marginal (edgeConflict G) a U
    let m := saturatedMean G a D W'
    let Y (e : G.edgeSet) :=
      edgeMarks G W e + saturatedMean G a (deleteVertexEdges G D (oppositeEndpoint G e w))
        (W'.erase (oppositeEndpoint G e w))
    have hp (e : G.edgeSet) : 0 ≤ p e := by
      unfold p marginal
      exact div_nonneg (sum_nonneg fun M _ => prod_nonneg fun f _ => ha f) (partition_pos _ _ _ ha).le
    have hb : 0 ≤ b ∧ b ≤ 1 := by dsimp [b]; split <;> norm_num
    have hSum : vacancy G a U w + ∑ e ∈ I, p e = 1 :=
      vacancy_add_incident_marginals G a ha U w
    have hP : (∑ e ∈ I, p e) ≤ 1 := by linarith [(vacancy_pos G a ha U w).le]
    have hStep (e : G.edgeSet) (he : e ∈ I) : b-1 ≤ Y e-m ∧ Y e-m ≤ b+1 := by
      have hw : w ∈ e.val := (mem_filter.mp he).2
      have heU : e ∈ U := (mem_filter.mp he).1
      have hD : D ⊂ U := by
        apply ssubset_of_subset_of_ne (filter_subset _ _)
        intro hh
        have hIn : e ∈ D := by
          change e ∈ U.filter (fun f => w ∉ f.val)
          rwa [hh]
        have hNot : w ∉ e.val := (mem_filter.mp hIn).2
        exact hNot hw
      let u := oppositeEndpoint G e w
      have hu : u ≠ w := (adj_oppositeEndpoint G e w hw).ne.symm
      have huEq : u = Sym2.Mem.other hw := by simp [u,oppositeEndpoint,hw]
      have hMarks : edgeMarks G W e = b + (if u ∈ W' then 1 else 0) := by
        rw [edgeMarks_endpoints G W e w hw,← huEq]
        simp [W',hu,b]
      have hh := ih D hD W' u
      dsimp only at hh
      change (if u ∈ W' then (1:ℝ) else 0)-1 ≤
        m - saturatedMean G a (deleteVertexEdges G D u) (W'.erase u) ∧
        m - saturatedMean G a (deleteVertexEdges G D u) (W'.erase u) ≤
          (if u ∈ W' then (1:ℝ) else 0)+1 at hh
      have hY : Y e = b + (if u ∈ W' then 1 else 0) +
          saturatedMean G a (deleteVertexEdges G D u) (W'.erase u) := by
        change edgeMarks G W e + _ = _
        rw [hMarks]
      rw [hY]
      exact ⟨by linarith only [hh.2],by linarith only [hh.1]⟩
    have hΔ : Δ = ∑ e ∈ I, p e*(Y e-m) := by
      have h := saturatedMean_delete_vertex G a ha U W w
      change saturatedMean G a U W = vacancy G a U w*m+∑ e ∈ I, p e*Y e at h
      change saturatedMean G a U W-m = _
      simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
      rw [h]
      nlinarith only [congrArg (fun t : ℝ => t*m) hSum]
    rw [hΔ]
    constructor
    · calc
        b-1 = 1*(b-1) := by ring
        _ ≤ (∑ e ∈ I, p e)*(b-1) :=
          mul_le_mul_of_nonpos_right hP (sub_nonpos.mpr hb.2)
        _ ≤ _ := by
          rw [sum_mul]
          exact sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hStep e he).1 (hp e)
    · calc
        _ ≤ (∑ e ∈ I, p e)*(b+1) := by
          rw [sum_mul]
          exact sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hStep e he).2 (hp e)
        _ ≤ 1*(b+1) := mul_le_mul_of_nonneg_right hP (by linarith [hb.1])
        _ = _ := one_mul _

private theorem edgeMarks_eq_vertex_sum (G : SimpleGraph V) (W : Finset V) (e : G.edgeSet) :
    edgeMarks G W e = ∑ v ∈ W, if v ∈ e.val then (1:ℝ) else 0 := by
  unfold edgeMarks
  rw [← sum_filter,← sum_filter]
  congr 1
  ext v
  simp only [mem_filter,Sym2.mem_toFinset,and_comm]

/-- The marked saturation mean is the sum of individual coverage
probabilities. -/
theorem saturatedMean_eq_sum_one_sub_vacancy (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (U : Finset G.edgeSet) (W : Finset V) :
    saturatedMean G a U W = ∑ v ∈ W, (1-vacancy G a U v) := by
  let T := matchings (edgeConflict G) U
  have hEdge :
      saturatedMean G a U W = ∑ e ∈ U, marginal (edgeConflict G) a U e * edgeMarks G W e := by
    unfold saturatedMean matchingMean marginal
    change (∑ M ∈ T, weight a M*(∑ e ∈ M, edgeMarks G W e)) / _ = _
    have hTerm (M : Finset G.edgeSet) (hM : M ∈ T) :
        weight a M*(∑ e ∈ M, edgeMarks G W e) =
        ∑ e ∈ U, if e ∈ M then weight a M*edgeMarks G W e else 0 := by
      have hF : U.filter (fun e => e ∈ M) = M := by
        ext e
        exact ⟨fun he => (mem_filter.mp he).2,
          fun he => mem_filter.mpr ⟨(mem_matchings.mp hM).1 he,he⟩⟩
      rw [← sum_filter,hF,mul_sum]
    rw [sum_congr rfl hTerm,sum_comm]
    simp only [div_eq_mul_inv, sum_mul, sum_filter]
    apply sum_congr rfl
    intro e _
    exact sum_congr rfl fun M _ => by by_cases h : e ∈ M <;> simp [h,mul_right_comm]
  rw [hEdge]
  simp_rw [edgeMarks_eq_vertex_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have h := vacancy_add_incident_marginals G a ha U w
  have h1 : (∑ e ∈ U, marginal (edgeConflict G) a U e * (if w ∈ e.val then 1 else 0)) =
      ∑ e ∈ incidentEdges G U w, marginal (edgeConflict G) a U e := by
    rw [incidentEdges,sum_filter]
    exact sum_congr rfl fun e _ => by split <;> simp
  rw [h1]
  linarith only [h]

/-- Probability that both specified vertices are uncovered. -/
noncomputable def jointVacancy (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (U : Finset G.edgeSet) (x y : V) : ℝ :=
  partition (edgeConflict G) a (deleteVertexEdges G (deleteVertexEdges G U x) y) /
    partition (edgeConflict G) a U

theorem jointVacancy_comm (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (U : Finset G.edgeSet) (x y : V) :
    jointVacancy G a U x y = jointVacancy G a U y x := by
  unfold jointVacancy
  congr 2
  ext e
  simp only [deleteVertexEdges,mem_filter]
  tauto

theorem jointVacancy_eq_product (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (U : Finset G.edgeSet) (x y : V) :
    jointVacancy G a U x y =
      vacancy G a U x * vacancy G a (deleteVertexEdges G U x) y := by
  unfold jointVacancy vacancy
  field_simp [((partition_pos _ _ _ ha).ne')]

theorem jointVacancy_on_edge_eq_residual (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (U : Finset G.edgeSet) (e : G.edgeSet) (x : V) (hx : x ∈ e.val) :
    jointVacancy G a U x (Sym2.Mem.other hx) =
      partition (edgeConflict G) a (residual (edgeConflict G) U {e}) /
        partition (edgeConflict G) a U := by
  unfold jointVacancy
  rw [residual_eq_delete_endpoints G U e x hx]

variable [Fintype V]

/-- Corollary 7.2 of Kahn–Kayll for simple graphs. When all individual
vacancies are at least `δ`, fewer than `2/δ` vertices, including the
query vertex, can have a joint vacancy below `δ²/2`. -/
theorem card_small_joint_vacancy (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (U : Finset G.edgeSet) (δ : ℝ) (hδ : 0 < δ)
    (hVac : ∀ w, δ ≤ vacancy G a U w) (x : V) :
    let W := insert x (univ.filter fun y => jointVacancy G a U x y < δ^2/2)
    (W.card : ℝ) < 2/δ := by
  intro W
  let D := deleteVertexEdges G U x
  have hx : x ∈ W := mem_insert_self _ _
  have hSmall (y : V) (hy : y ∈ W.erase x) : vacancy G a D y ≤ δ/2 := by
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    have hy₀ : jointVacancy G a U x y < δ^2/2 :=
      (mem_filter.mp ((mem_insert.mp hy).resolve_left hne)).2
    rw [jointVacancy_eq_product G a ha] at hy₀
    by_contra! hyLarge
    have h₀ := mul_le_mul_of_nonneg_right (hVac x) (vacancy_pos G a ha D y).le
    have h₁ := mul_lt_mul_of_pos_left hyLarge hδ
    nlinarith only [hy₀,h₀,h₁]
  have hLo : ((W.erase x).card : ℝ)*(1-δ/2) ≤ saturatedMean G a D (W.erase x) := by
    rw [saturatedMean_eq_sum_one_sub_vacancy G a ha]
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun y hy => sub_le_sub_left (hSmall y hy) _
  have hHi : saturatedMean G a U W ≤ (W.card:ℝ)*(1-δ) := by
    rw [saturatedMean_eq_sum_one_sub_vacancy G a ha]
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun y _ => sub_le_sub_left (hVac y) _
  have hDel := (saturatedMean_delete_vertex_bounds G a ha U W x).1
  simp only [hx,ite_true,sub_self] at hDel
  have h := hLo.trans ((sub_nonneg.mp hDel).trans hHi)
  have hCard : ((W.erase x).card : ℝ) = (W.card : ℝ)-1 := by
    rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x,hx⟩),Nat.cast_one]
  rw [hCard] at h
  apply (lt_div_iff₀ hδ).mpr
  nlinarith only [h,hδ]

end OverfullWork.Kahn
