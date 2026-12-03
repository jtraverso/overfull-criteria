module

public import OverfullWork.ChenShanOrdinaryPatternSelection
public import OverfullWork.ChenShanBoundaryBundleSchedule

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

variable {V I Z : Type*} [Fintype V] [Fintype I] [Fintype Z] [Nonempty I]

abbrev OrdinaryPatternColor (count : OrdinaryBoundaryPattern I Z → ℕ) :=
  Σ p : OrdinaryBoundaryPattern I Z, Fin (count p)

noncomputable def ordinaryPatternBundleColors (count : OrdinaryBoundaryPattern I Z → ℕ)
    (b : OrdinaryPatternBundle I Z) : Finset (OrdinaryPatternColor count) :=
  univ.filter (fun c => ordinaryPatternUses b c.1 = true)

omit [Fintype V] [Nonempty I] in
theorem ordinary_pattern_bundle_colors_card (count : OrdinaryBoundaryPattern I Z → ℕ)
    (b : OrdinaryPatternBundle I Z) :
    ((ordinaryPatternBundleColors count b).card : ℝ) =
      patternDemand ordinaryPatternUses (fun p => count p) b := by
  classical
  unfold ordinaryPatternBundleColors patternDemand
  rw [card_filter, Nat.cast_sum, Fintype.sum_sigma]
  apply sum_congr rfl
  intro p _
  by_cases hp : ordinaryPatternUses b p = true <;> simp [hp]

theorem ordinary_joining_bundle_incidence_le (G : SimpleGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (a : ℕ)
    (hOutside : ∀ i v, v ∈ U i → (G.neighborFinset v \ U i).card ≤ a)
    (p : {pair : Sym2 I // ¬ pair.IsDiag}) (v : V) :
    ((ordinaryJoiningBundle G U p.val).filter (fun e => v ∈ e.toFinset)).card ≤ a := by
  by_cases hv : v ∈ univ.biUnion U
  · obtain ⟨i,_,hvi⟩ := mem_biUnion.mp hv
    refine (card_le_card (t := (G.neighborFinset v \ U i).map (Sym2.mkEmbedding v)) ?_).trans ?_
    · intro e he
      obtain ⟨he,hMem⟩ := mem_filter.mp he
      have hBond := (mem_filter.mp he).2.2
      have heG : e ∈ G.edgeFinset := (mem_filter.mp he).1
      induction e using Sym2.inductionOn with
      | hf x y =>
        have hEnds : ∀ u w, G.Adj u w → s(u,w) = s(x,y) → u = v → w ∉ U i := by
          intro u w _ heq huv hw
          have hu : u ∈ U i := huv.symm ▸ hvi
          rw [← heq,Sym2.map_mk,ordinaryQuotient_part U hDis i hu,
            ordinaryQuotient_part U hDis i hw] at hBond
          exact p.property (hBond ▸ (by simp : s(i,i).IsDiag))
        rw [Sym2.mem_toFinset,Sym2.mem_iff] at hMem
        rcases hMem with rfl | rfl
        · have hAdj := mem_edgeFinset.mp heG
          exact mem_map.mpr ⟨y,mem_sdiff.mpr
            ⟨(mem_neighborFinset _ _ _).mpr hAdj,hEnds v y hAdj rfl rfl⟩,rfl⟩
        · have hAdj := (mem_edgeFinset.mp heG).symm
          exact mem_map.mpr ⟨x,mem_sdiff.mpr
            ⟨(mem_neighborFinset _ _ _).mpr hAdj,hEnds v x hAdj Sym2.eq_swap rfl⟩,Sym2.eq_swap⟩
    · simpa only [card_map] using hOutside i v hvi
  · have he : (ordinaryJoiningBundle G U p.val).filter (fun e => v ∈ e.toFinset) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,hv'⟩ := mem_filter.mp he
      exact hv ((mem_filter.mp he).2.1 v (Sym2.mem_toFinset.mp hv'))
    rw [he,card_empty]
    exact Nat.zero_le _

omit [Fintype V] in
private theorem sym2_footprint_card (e : Sym2 V) : e.toFinset.card ≤ 2 := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    rw [Sym2.toFinset_mk_eq]
    exact (card_insert_le _ _).trans_eq (by simp)

private theorem integer_bundle_budget (n d t a : ℕ) (η : ℝ)
    (hDemand : (n : ℝ) ≤ (1-η) * d) (hMargin : (t : ℝ) * a ≤ η * d) :
    n + t*a ≤ d := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [hDemand,hMargin]

private theorem schedule_active_bundles {J C E W : Type*}
    (active : Finset J) (colors : J → Finset C) (copies : J → Finset E)
    (footprint : E → Finset W) (initial : C → Finset W) (size t a : ℕ)
    (hOcc : ∀ c, (initial c).card + size * (active.filter (fun b => c ∈ colors b)).card ≤ t)
    (hSize : ∀ e, (footprint e).card ≤ size)
    (hInc : ∀ b ∈ active, ∀ v, ((copies b).filter (fun e => v ∈ footprint e)).card ≤ a)
    (hRoom : ∀ b ∈ active, (colors b).card + t * a ≤ (copies b).card)
    (hActive : ∀ b, (colors b).Nonempty → b ∈ active) :
    ∃ assign : ∀ b, ↥(colors b) ↪ ↥(copies b),
      (∀ b c, Disjoint (footprint (assign b c).val) (initial c.val)) ∧
      ∀ b b' (c : ↥(colors b)) (c' : ↥(colors b')), b ≠ b' → c.val = c'.val →
        Disjoint (footprint (assign b c).val) (footprint (assign b' c').val) := by
  obtain ⟨selected,hInitial,hSeparate⟩ :=
    exists_boundary_footprint_schedule_of_card active colors copies footprint initial size t a
      hOcc hSize hInc hRoom
  let label (b) (c : ↥(colors b)) : ↥active := ⟨b,hActive b ⟨c.val,c.property⟩⟩
  let assign (b) : ↥(colors b) ↪ ↥(copies b) :=
    ⟨fun c => selected (label b c) c,fun c c' he => (selected (label b c)).injective he⟩
  refine ⟨assign,fun b c => hInitial (label b c) c,?_⟩
  intro b b' c c' hne he
  exact hSeparate (label b c) (label b' c') c c' (fun h => hne (congrArg Subtype.val h)) he

set_option maxHeartbeats 400000 in
/-- The joins are chosen before exceptional edges. A color has at most
six occupied vertices during this stage. Distinct requests use distinct
edges, including requests from different joining bundles. -/
theorem exists_selected_ordinary_joins (G : SimpleGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (a : ℕ)
    (hOutside : ∀ i v, v ∈ U i → (G.neighborFinset v \ U i).card ≤ a)
    (count : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V) → ℕ)
    (hJoins : ∀ p, 0 < count p → p.joiningPairs.card ≤ 3) (η : ℝ)
    (hDemand : ∀ b, patternDemand ordinaryPatternUses (fun p => count p) b ≤
      (1 - η) * (ordinaryPatternBundleEdges G U b).card)
    (hMargin : ∀ b p, 0 < count p → ordinaryPatternUses b p = true →
      (6 : ℝ) * a ≤ η * (ordinaryPatternBundleEdges G U b).card) :
    let colors := fun b : {pair : Sym2 I // ¬ pair.IsDiag} => ordinaryPatternBundleColors count (.inr b)
    ∃ assign : ∀ b, ↥(colors b) ↪ ↥(ordinaryJoiningBundle G U b.val),
      (∀ b b' (c : ↥(colors b)) (c' : ↥(colors b')), b ≠ b' →
        (assign b c).val ≠ (assign b' c').val) ∧
      (∀ b b' (c : ↥(colors b)) (c' : ↥(colors b')), b ≠ b' → c.val = c'.val →
        Disjoint (assign b c).val.toFinset (assign b' c').val.toFinset) := by
  intro colors
  let copies := fun b : {pair : Sym2 I // ¬ pair.IsDiag} => ordinaryJoiningBundle G U b.val
  let active := univ.filter (fun b => (colors b).Nonempty)
  have hOcc (c : OrdinaryPatternColor count) :
      (∅ : Finset V).card + 2 * (active.filter (fun b => c ∈ colors b)).card ≤ 6 := by
    have hSub : active.filter (fun b => c ∈ colors b) ⊆ c.1.joiningPairs := by
      intro b hb
      have hc := (mem_filter.mp hb).2
      exact of_decide_eq_true ((mem_filter.mp hc).2)
    have hh := (card_le_card hSub).trans (hJoins c.1 (Nat.zero_lt_of_lt c.2.isLt))
    simp only [card_empty,zero_add]
    omega
  have hRoom : ∀ b ∈ active, (colors b).card + 6 * a ≤ (copies b).card := by
    intro b hb
    obtain ⟨c,hc⟩ := (mem_filter.mp hb).2
    have hd := hDemand (.inr b)
    rw [← ordinary_pattern_bundle_colors_card] at hd
    have hm := hMargin (.inr b) c.1 (Nat.zero_lt_of_lt c.2.isLt) (mem_filter.mp hc).2
    change (6 : ℝ) * a ≤ η * (copies b).card at hm
    exact integer_bundle_budget (colors b).card (copies b).card 6 a η hd hm
  have hInc (b : {pair : Sym2 I // ¬ pair.IsDiag}) (_ : b ∈ active) (v : V) :
      ((copies b).filter (fun e => v ∈ e.toFinset)).card ≤ a :=
    ordinary_joining_bundle_incidence_le G U hDis a hOutside b v
  have hSchedule : ∃ assign : ∀ b, ↥(colors b) ↪ ↥(copies b),
      (∀ b c, Disjoint (assign b c).val.toFinset (∅ : Finset V)) ∧
      ∀ b b' (c : ↥(colors b)) (c' : ↥(colors b')), b ≠ b' → c.val = c'.val →
        Disjoint (assign b c).val.toFinset (assign b' c').val.toFinset := by
    refine @schedule_active_bundles {pair : Sym2 I // ¬pair.IsDiag} (OrdinaryPatternColor count)
      (Sym2 V) V active colors copies (fun e => e.toFinset) (fun _ => ∅) 2 6 a ?_ ?_ ?_ ?_ ?_
    · intro c
      rw [Finset.filter_congr_decidable active (fun b => c ∈ colors b) _]
      exact hOcc c
    · exact sym2_footprint_card
    · intro b hb v
      rw [Finset.filter_congr_decidable (copies b) (fun e => v ∈ e.toFinset) _]
      exact hInc b hb v
    · exact hRoom
    · intro b hb
      exact mem_filter.mpr ⟨mem_univ _,hb⟩
  obtain ⟨assign,_,hSafe⟩ := hSchedule
  refine ⟨assign,?_,?_⟩
  · intro b b' c c' hne he
    have h₁ := (mem_filter.mp (assign b c).property).2.2
    have h₂ := (mem_filter.mp (assign b' c').property).2.2
    apply hne
    exact Subtype.ext (h₁.symm.trans ((congrArg (Sym2.map (ordinaryQuotient U).part) he).trans h₂))
  · intro b b' c c' hne he
    exact hSafe b b' c c' hne he

set_option maxHeartbeats 400000 in
/-- After choosing the joins, allocate exceptional-to-core edges with
distinct ordinary endpoints in each color, avoiding the join endpoints. -/
theorem exists_selected_ordinary_exception_neighbors (G : SimpleGraph V) (U : I → Finset V)
    (t a : ℕ) (ha : 1 ≤ a) (ht : ((univ.biUnion U)ᶜ : Finset V).card ≤ t)
    (count : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V) → ℕ)
    (occupied : OrdinaryPatternColor count → Finset V) (hOccupied : ∀ c, (occupied c).card ≤ 6)
    (η : ℝ)
    (hDemand : ∀ b, patternDemand ordinaryPatternUses (fun p => count p) b ≤
      (1 - η) * (ordinaryPatternBundleEdges G U b).card)
    (hMargin : ∀ b p, 0 < count p → ordinaryPatternUses b p = true →
      (t + 6 : ℝ) * a ≤ η * (ordinaryPatternBundleEdges G U b).card) :
    let colors := fun b : ↥((univ.biUnion U)ᶜ : Finset V) × I =>
      ordinaryPatternBundleColors count (.inl b)
    let neighbors := fun b : ↥((univ.biUnion U)ᶜ : Finset V) × I => G.neighborFinset b.1.val ∩ U b.2
    ∃ assign : ∀ b, ↥(colors b) ↪ ↥(neighbors b),
      (∀ b c, (assign b c).val ∉ occupied c.val) ∧
      ∀ b b' (c : ↥(colors b)) (c' : ↥(colors b')), b ≠ b' → c.val = c'.val →
        (assign b c).val ≠ (assign b' c').val := by
  intro colors neighbors
  let active := univ.filter (fun b => (colors b).Nonempty)
  have hOcc (c : OrdinaryPatternColor count) :
      (occupied c).card + (active.filter (fun b => c ∈ colors b)).card ≤ t + 6 := by
    have hSize : (active.filter (fun b => c ∈ colors b)).card ≤
        (univ : Finset ↥((univ.biUnion U)ᶜ : Finset V)).card := by
      refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
      intro b hb b' hb' he
      have hReq (d) (hd : d ∈ active.filter (fun b => c ∈ colors b)) :
          c.1.assignedCore d.1 = d.2 :=
        (of_decide_eq_true ((mem_filter.mp (mem_filter.mp hd).2).2) :
          ¬ c.1.paired d.1 ∧ c.1.assignedCore d.1 = d.2).2
      exact Prod.ext he ((hReq b hb).symm.trans ((congrArg c.1.assignedCore he).trans (hReq b' hb')))
    rw [card_univ,Fintype.card_coe] at hSize
    have h := hOccupied c
    omega
  have hInc (b) (v : V) : ((neighbors b).filter (fun e => e = v)).card ≤ a := by
    apply le_trans (card_le_card (t := {v}) (fun e he => mem_singleton.mpr (mem_filter.mp he).2))
    simpa using ha
  have hRoom : ∀ b ∈ active, (colors b).card + (t + 6) * a ≤ (neighbors b).card := by
    intro b hb
    obtain ⟨c,hc⟩ := (mem_filter.mp hb).2
    have hd := hDemand (.inl b)
    rw [← ordinary_pattern_bundle_colors_card] at hd
    have hm := hMargin (.inl b) c.1 (Nat.zero_lt_of_lt c.2.isLt) (mem_filter.mp hc).2
    have hCard : (ordinaryPatternBundleEdges G U (.inl b)).card = (neighbors b).card := card_map _
    rw [hCard] at hd hm
    exact integer_bundle_budget (colors b).card (neighbors b).card (t+6) a η hd
      (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hm)
  have hOcc' (c) : (occupied c).card + 1 * (active.filter (fun b => c ∈ colors b)).card ≤ t+6 := by
    simpa only [one_mul] using hOcc c
  have hInc' (b) (_ : b ∈ active) (v : V) :
      ((neighbors b).filter (fun e => v ∈ ({e} : Finset V))).card ≤ a := by
    simpa [eq_comm] using hInc b v
  have hSchedule : ∃ assign : ∀ b, ↥(colors b) ↪ ↥(neighbors b),
      (∀ b c, Disjoint ({(assign b c).val} : Finset V) (occupied c.val)) ∧
      ∀ b b' (c : ↥(colors b)) (c' : ↥(colors b')), b ≠ b' → c.val = c'.val →
        Disjoint ({(assign b c).val} : Finset V) {(assign b' c').val} := by
    refine @schedule_active_bundles (↥((univ.biUnion U)ᶜ : Finset V) × I) (OrdinaryPatternColor count)
      V V active colors neighbors (fun e => {e}) occupied 1 (t+6) a ?_ ?_ ?_ ?_ ?_
    · intro c
      rw [Finset.filter_congr_decidable active (fun b => c ∈ colors b) _]
      exact hOcc' c
    · intro e
      simp
    · intro b hb v
      rw [Finset.filter_congr_decidable (neighbors b) (fun e => v ∈ ({e} : Finset V)) _]
      exact hInc' b hb v
    · exact hRoom
    · intro b hb
      exact mem_filter.mpr ⟨mem_univ _,hb⟩
  obtain ⟨assign,hInitial,hSeparate⟩ := hSchedule
  refine ⟨assign,fun b c => by simpa using hInitial b c,?_⟩
  intro b b' c c' hne he
  simpa using hSeparate b b' c c' hne he

set_option maxHeartbeats 400000 in
/-- Realize the exterior requests of all selected colors in the order
of Lemma 5.27. The exceptional requests avoid the chosen join endpoints. -/
theorem exists_selected_ordinary_boundary_edges (G : SimpleGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (t a : ℕ) (ha : 1 ≤ a)
    (ht : ((univ.biUnion U)ᶜ : Finset V).card ≤ t)
    (hOutside : ∀ i v, v ∈ U i → (G.neighborFinset v \ U i).card ≤ a)
    (count : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V) → ℕ)
    (hJoins : ∀ p, 0 < count p → p.joiningPairs.card ≤ 3) (η : ℝ)
    (hDemand : ∀ b, patternDemand ordinaryPatternUses (fun p => count p) b ≤
      (1 - η) * (ordinaryPatternBundleEdges G U b).card)
    (hMargin : ∀ b p, 0 < count p → ordinaryPatternUses b p = true →
      (t + 8 : ℝ) * a ≤ η * (ordinaryPatternBundleEdges G U b).card) :
    let joinColors := fun b : {pair : Sym2 I // ¬ pair.IsDiag} =>
      ordinaryPatternBundleColors count (.inr b)
    let excColors := fun b : ↥((univ.biUnion U)ᶜ : Finset V) × I =>
      ordinaryPatternBundleColors count (.inl b)
    let neighbors := fun b : ↥((univ.biUnion U)ᶜ : Finset V) × I => G.neighborFinset b.1.val ∩ U b.2
    ∃ (join : ∀ b, ↥(joinColors b) ↪ ↥(ordinaryJoiningBundle G U b.val))
      (exc : ∀ b, ↥(excColors b) ↪ ↥(neighbors b)),
      (∀ b b' (c : ↥(joinColors b)) (c' : ↥(joinColors b')), b ≠ b' →
        (join b c).val ≠ (join b' c').val) ∧
      (∀ b b' (c : ↥(joinColors b)) (c' : ↥(joinColors b')), b ≠ b' → c.val = c'.val →
        Disjoint (join b c).val.toFinset (join b' c').val.toFinset) ∧
      (∀ b b' (c : ↥(excColors b)) (c' : ↥(excColors b')), b ≠ b' → c.val = c'.val →
        (exc b c).val ≠ (exc b' c').val) ∧
      ∀ b j (c : ↥(excColors b)) (c' : ↥(joinColors j)), c.val = c'.val →
        (exc b c).val ∉ (join j c').val.toFinset := by
  intro joinColors excColors neighbors
  obtain ⟨join,hDistinct,hDisjoint⟩ :=
    exists_selected_ordinary_joins G U hDis a hOutside count hJoins η hDemand
      (fun b p hp hb => (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) t] : (6 : ℝ) ≤ t + 8)
        (Nat.cast_nonneg a)).trans (hMargin b p hp hb))
  have hColor (c : OrdinaryPatternColor count) (b : ↥c.1.joiningPairs) : c ∈ joinColors b.val :=
    mem_filter.mpr ⟨mem_univ _,decide_eq_true b.property⟩
  let piece (c : OrdinaryPatternColor count) (b : ↥c.1.joiningPairs) :=
    (join b.val ⟨c,hColor c b⟩).val.toFinset
  let occupied (c : OrdinaryPatternColor count) := c.1.joiningPairs.attach.biUnion (piece c)
  have hOcc (c : OrdinaryPatternColor count) : (occupied c).card ≤ 6 := by
    have hCount := hJoins c.1 (Nat.zero_lt_of_lt c.2.isLt)
    calc
      _ ≤ ∑ b ∈ c.1.joiningPairs.attach, (piece c b).card := card_biUnion_le
      _ ≤ ∑ _b ∈ c.1.joiningPairs.attach, 2 := sum_le_sum (fun b _ => sym2_footprint_card _)
      _ ≤ 6 := by simp only [sum_const,card_attach,smul_eq_mul]; omega
  obtain ⟨exc,hAvoid,hExc⟩ :=
    exists_selected_ordinary_exception_neighbors G U t a ha ht count occupied hOcc η hDemand
      (fun b p hp hb => (mul_le_mul_of_nonneg_right (by linarith : (t + 6 : ℝ) ≤ t + 8)
        (Nat.cast_nonneg a)).trans (hMargin b p hp hb))
  refine ⟨join,exc,hDistinct,hDisjoint,hExc,?_⟩
  rintro b j c c' he h
  apply hAvoid b c
  have hj : j ∈ c.val.1.joiningPairs := by
    rw [he]
    exact of_decide_eq_true (mem_filter.mp c'.property).2
  let j' : ↥c.val.1.joiningPairs := ⟨j,hj⟩
  have hEq : (⟨c.val,hColor c.val j'⟩ : ↥(joinColors j)) = c' := Subtype.ext he
  exact mem_biUnion.mpr ⟨j',mem_attach _ _,by simpa only [piece,j',hEq] using h⟩

end OverfullWork.ChenShan
