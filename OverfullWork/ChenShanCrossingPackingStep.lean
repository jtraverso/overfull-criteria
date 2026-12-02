module

public import OverfullWork.ChenShanCrossingPackingCounts

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

variable {L R I : Type*} [Fintype L] [Fintype R]

private theorem restricted_neighbors_card {V : Type*} [Fintype V]
    (A P U X : Finset V) :
    (univ.filter (fun y : ↥Xᶜ => y.val ∈ A \ (P ∪ U))).card =
      ((A \ (P ∪ U)) \ X).card := by
  apply card_bij (fun y _ => y.val)
  · intro y hy
    exact mem_sdiff.mpr ⟨(mem_filter.mp hy).2,mem_compl.mp y.prop⟩
  · intro x _ y _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨hA,hX⟩ := mem_sdiff.mp hy
    exact ⟨⟨y,mem_compl.mpr hX⟩,mem_filter.mpr ⟨mem_univ _,hA⟩,rfl⟩

private theorem reserve_degree_loss {V : Type*}
    (P U : Finset V) : (P \ U).card+(U ∩ P).card = P.card := by
  rw [inter_comm]
  exact card_sdiff_add_card_inter P U

/-- The matching round on the actual history of used edges. Degrees
outside the reserve follow from the omission history. Both vertex
load bounds survive, and the increase in the number of used reserve
edges is bounded by the repair length times the Hall deficit. -/
theorem CrossingMatchingHistory.exists_next_matching [DecidableEq I]
    (X : I → Finset L) (Y : I → Finset R) (G P : Finset (L × R))
    (S : Finset I) (j : I) (hj : j ∉ S)
    (H : CrossingMatchingHistory X Y (fun x y => (x,y) ∈ G) S)
    (m cap sat b r r' t : ℕ) (Δ p ε : ℝ)
    (hL : Fintype.card L = m) (hR : Fintype.card R = m) (hOmit : (X j).card = (Y j).card)
    (hP : P ⊆ G) (hε : 0 ≤ ε)
    (hGL : ∀ x, |((crossingRow G x).card:ℝ)-Δ| ≤ ε)
    (hGR : ∀ y, |((crossingColumn G y).card:ℝ)-Δ| ≤ ε)
    (hPL : ∀ x, |((crossingRow P x).card:ℝ)-p*Δ| ≤ 2*ε)
    (hPR : ∀ y, |((crossingColumn P y).card:ℝ)-p*Δ| ≤ 2*ε)
    (hOmitCard : ((X j).card:ℝ) ≤ ε)
    (hAbsL : ∀ x, ((S.filter fun i => x ∈ X i).card:ℝ) ≤ ε)
    (hAbsR : ∀ y, ((S.filter fun i => y ∈ Y i).card:ℝ) ≤ ε)
    (hLeft : ∀ x, (crossingRow (H.used ∩ P) x).card ≤ cap)
    (hRight : ∀ y, (crossingColumn (H.used ∩ P) y).card ≤ cap)
    (hSat : (H.used ∩ P).card < cap*(sat+1))
    (hd : 0 < (1-p)*Δ-(S.card:ℝ))
    (hDense : (sat:ℝ) ≤ (1-p)*Δ-(S.card:ℝ)-4*ε)
    (hDeficit : 8*ε*m+((H.used ∩ P).card:ℝ) < ((1-p)*Δ-(S.card:ℝ))*(b+1))
    (hr' : 0 < r')
    (hRoom : (X j).card+2*sat+b*(m/r'+4)+r' ≤ r)
    (hResL : ∀ x, t+(X j).card+2*sat+b*(m/r'+4)+cap ≤ (crossingRow P x).card)
    (hResR : ∀ y, t+cap ≤ (crossingColumn P y).card)
    (hExpand : ∀ W : Finset L, t ≤ W.card → W.card+t ≤ m →
      W.card+(r+cap) ≤ (univ.filter (fun y : R =>
        r+cap ≤ (W.filter fun x => (x,y) ∈ P).card)).card) :
    ∃ (f : ↥(X j)ᶜ ≃ ↥(Y j)ᶜ) (hG : ∀ x, (x.val,(f x).val) ∈ G)
      (hDis : Disjoint (crossingMatchingEdges f) H.used),
      let H' := H.insert hj f hG hDis
      (∀ x, (crossingRow (H'.used ∩ P) x).card ≤ cap) ∧
      (∀ y, (crossingColumn (H'.used ∩ P) y).card ≤ cap) ∧
        (H'.used ∩ P).card ≤ (H.used ∩ P).card+b*(m/r'+4) := by
  let A : Finset ↥(X j)ᶜ := univ.filter (fun x => cap ≤ (crossingRow (H.used ∩ P) x.val).card)
  let B : Finset ↥(Y j)ᶜ := univ.filter (fun y => cap ≤ (crossingColumn (H.used ∩ P) y.val).card)
  let E (x : ↥(X j)ᶜ) (y : ↥(Y j)ᶜ) := (x.val,y.val) ∈ G \ (P ∪ H.used)
  letI : DecidableRel E := fun x y => Classical.propDecidable (E x y)
  let Q (x : L) (y : R) := (x,y) ∈ P \ H.used
  letI : DecidableRel Q := fun x y => Classical.propDecidable (Q x y)
  let d := (1-p)*Δ-(S.card:ℝ)
  have hAS : A.card ≤ sat := by
    have hSub : A.map (Function.Embedding.subtype _) ⊆
        univ.filter (fun x => cap ≤ (crossingRow (H.used ∩ P) x).card) := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    have hDeg := (Nat.mul_le_mul_left cap
      (show A.card ≤ _ by simpa only [card_map] using card_le_card hSub)).trans
      (crossing_saturated_rows_card (H.used ∩ P) cap)
    by_contra! h
    have hc := (Nat.mul_le_mul_left cap (show sat+1 ≤ A.card by omega)).trans hDeg
    exact (not_le_of_gt hSat) hc
  have hBS : B.card ≤ sat := by
    have hSub : B.map (Function.Embedding.subtype _) ⊆
        univ.filter (fun y => cap ≤ (crossingColumn (H.used ∩ P) y).card) := by
      intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩
    have hDeg := (Nat.mul_le_mul_left cap
      (show B.card ≤ _ by simpa only [card_map] using card_le_card hSub)).trans
      (crossing_saturated_columns_card (H.used ∩ P) cap)
    by_contra! h
    have hc := (Nat.mul_le_mul_left cap (show sat+1 ≤ B.card by omega)).trans hDeg
    exact (not_le_of_gt hSat) hc
  obtain ⟨hCountL,hCountR⟩ := crossing_history_incidence_counts S X Y H.matching H.disjoint
  have hLow (x : ↥(X j)ᶜ) : d-4*ε ≤ ((univ.filter (E x)).card:ℝ) := by
    have he : univ.filter (E x) =
        univ.filter (fun y : ↥(Y j)ᶜ =>
          y.val ∈ crossingRow G x.val \ (crossingRow P x.val ∪ crossingRow H.used x.val)) := by
      ext y
      simp only [E,mem_filter,mem_sdiff,mem_union,mem_crossingRow]
    rw [he,restricted_neighbors_card]
    apply (crossing_outside_reserve_degree_bounds _ _ _ _
      (fun _ hy => mem_crossingRow.mpr (hP (mem_crossingRow.mp hy)))
      (fun _ hy => mem_crossingRow.mpr (H.used_supported (mem_crossingRow.mp hy)))
      S.card _ (hCountL x.val) Δ p ε (hGL x.val) (hPL x.val) (hAbsL x.val)
      (by simpa only [← hOmit] using hOmitCard)).1
  let load (y : ↥(Y j)ᶜ) : ℝ := (crossingColumn (H.used ∩ P) y.val).card
  have hBoundsR (y : ↥(Y j)ᶜ) :
      d-4*ε ≤ ((univ.filter (fun x => E x y)).card:ℝ) ∧
        ((univ.filter (fun x => E x y)).card:ℝ) ≤ d+4*ε+load y := by
    have he : univ.filter (fun x => E x y) =
        univ.filter (fun x : ↥(X j)ᶜ =>
          x.val ∈ crossingColumn G y.val \ (crossingColumn P y.val ∪ crossingColumn H.used y.val)) := by
      ext x
      simp only [E,mem_filter,mem_sdiff,mem_union,mem_crossingColumn]
    have hLoad : crossingColumn P y.val ∩ crossingColumn H.used y.val =
        crossingColumn (H.used ∩ P) y.val := by ext x; simp [and_comm]
    rw [he,restricted_neighbors_card]
    simpa only [hLoad,load,d] using crossing_outside_reserve_degree_bounds
      (crossingColumn G y.val) (crossingColumn P y.val) (crossingColumn H.used y.val) (X j)
      (fun _ hx => mem_crossingColumn.mpr (hP (mem_crossingColumn.mp hx)))
      (fun _ hx => mem_crossingColumn.mpr (H.used_supported (mem_crossingColumn.mp hx)))
      S.card _ (hCountR y.val) Δ p ε (hGR y.val) (hPR y.val) (hAbsR y.val) hOmitCard
  have hLS : Fintype.card ↥(X j)ᶜ ≤ m := by
    rw [Fintype.card_coe,← hL]; exact card_le_univ _
  have hRS : Fintype.card ↥(Y j)ᶜ ≤ m := by
    rw [Fintype.card_coe,← hR]; exact card_le_univ _
  have hBudget : 2*(4*ε)*m+(∑ y,load y) < d*(b+1) := by
    have hSum : ∑ y, load y ≤ ((H.used ∩ P).card:ℝ) := by
      rw [← crossingColumns_card_sum (H.used ∩ P),Nat.cast_sum]
      let emb : ↥(Y j)ᶜ ↪ R := Function.Embedding.subtype _
      change (∑ y : ↥(Y j)ᶜ, ((crossingColumn (H.used ∩ P) (emb y)).card:ℝ)) ≤ _
      rw [← sum_map (univ : Finset ↥(Y j)ᶜ) emb (fun y => ((crossingColumn (H.used ∩ P) y).card:ℝ))]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    linarith only [hDeficit,hSum]
  have hHall := matching_hall_deficit_of_degree_bounds E m b d (4*ε) load hLS hRS hd
    (by positivity) (fun _ => by positivity) hLow (fun y => (hBoundsR y).2) hBudget
  have hSafe (x : L) :
      t+(X j).card+2*sat+b*(m/r'+4) ≤ (univ.filter (Q x)).card := by
    have he : crossingRow (P \ H.used) x = crossingRow P x \ crossingRow H.used x := by
      ext y; simp only [mem_crossingRow,mem_sdiff]
    have hu : crossingRow (H.used ∩ P) x = crossingRow H.used x ∩ crossingRow P x := by
      ext y; simp only [mem_crossingRow,mem_inter]
    have h := reserve_degree_loss (crossingRow P x) (crossingRow H.used x)
    have hl := hLeft x
    have hh := hResL x
    have h := (show t+(X j).card+2*sat+b*(m/r'+4) ≤ (crossingRow (P \ H.used) x).card from by
      rw [he]
      rw [hu] at hl
      omega)
    have hEq : univ.filter (Q x) = crossingRow (P \ H.used) x := by
      ext y
      simp [Q]
    rwa [hEq]
  have hSafeR (y : R) : t ≤ (univ.filter (fun x => Q x y)).card := by
    have he : crossingColumn (P \ H.used) y = crossingColumn P y \ crossingColumn H.used y := by
      ext x; simp only [mem_crossingColumn,mem_sdiff]
    have hu : crossingColumn (H.used ∩ P) y = crossingColumn H.used y ∩ crossingColumn P y := by
      ext x; simp only [mem_crossingColumn,mem_inter]
    have h := reserve_degree_loss (crossingColumn P y) (crossingColumn H.used y)
    have hl := hRight y
    have hh := hResR y
    have h := (show t ≤ (crossingColumn (P \ H.used) y).card from by
      rw [he]
      rw [hu] at hl
      omega)
    have hEq : univ.filter (fun x => Q x y) = crossingColumn (P \ H.used) y := by
      ext x
      simp [Q]
    rwa [hEq]
  have hExpand' := crossing_reserve_after_used_edges P H.used cap r t
    (by simpa only [hL] using hExpand) (by simpa only [inter_comm P H.used] using hRight)
  obtain ⟨f,U,hU,hIn,hOut,hIff,hProtected⟩ :=
    exists_crossing_matching_with_omissions (X j) (Y j) A B E
      Q b r r' t (hL.trans hR.symm) hOmit
      (fun _ _ he hp => (mem_sdiff.mp he).2 (mem_union_left _ (mem_sdiff.mp hp).1)) hHall
      (fun x _ => by exact_mod_cast (show (A.card:ℝ) ≤ _ from
        (by exact_mod_cast hAS : (A.card:ℝ) ≤ sat).trans (hDense.trans (hLow x))))
      (fun y _ => by exact_mod_cast (show (B.card:ℝ) ≤ _ from
        (by exact_mod_cast hBS : (B.card:ℝ) ≤ sat).trans (hDense.trans (hBoundsR y).1)))
      hr' (by rw [hL]; omega) hSafeR (fun x => by rw [hL]; have h := hSafe x; omega) (by
        intro W h₁ h₂
        refine (hExpand' W h₁ h₂).trans (card_le_card ?_)
        intro y hy
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        have he := (mem_filter.mp hy).2
        convert he using 1
        congr 1
        ext x
        simp [Q])
  have hAll (x : ↥(X j)ᶜ) : (x.val,(f x).val) ∈ G ∧ (x.val,(f x).val) ∉ H.used := by
    by_cases hx : x ∈ U
    · exact ⟨hP (mem_sdiff.mp (hIn x hx)).1,(mem_sdiff.mp (hIn x hx)).2⟩
    · have h := mem_sdiff.mp (hOut x hx)
      exact ⟨h.1,fun he => h.2 (mem_union_right _ he)⟩
  have hDis : Disjoint (crossingMatchingEdges f) H.used := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hxy
    obtain ⟨a,rfl,hy⟩ := (mem_crossingMatchingEdges f x y).mp hxy
    exact hy ▸ (hAll a).2
  have hG (x : ↥(X j)ᶜ) := (hAll x).1
  have hPU (x : ↥(X j)ᶜ) : (x.val,(f x).val) ∈ P ↔ x ∈ U :=
    ⟨fun h => (hIff x).mp (mem_sdiff.mpr ⟨h,(hAll x).2⟩),
      fun h => (mem_sdiff.mp (hIn x h)).1⟩
  have hCap (x : ↥(X j)ᶜ) (hx : (x.val,(f x).val) ∈ P) :
      (crossingRow (H.used ∩ P) x.val).card < cap ∧
        (crossingColumn (H.used ∩ P) (f x).val).card < cap := by
    obtain ⟨ha,hb⟩ := hProtected x ((hPU x).mp hx)
    exact ⟨lt_of_not_ge (fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩)),
      lt_of_not_ge (fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  obtain ⟨hl,hr,ht⟩ := crossing_matching_reserve_update f P H.used cap hDis hLeft hRight hCap
  refine ⟨f,hG,hDis,?_⟩
  dsimp only
  rw [H.used_insert hj f hG hDis]
  exact ⟨hl,hr,ht.trans_le (Nat.add_le_add_left ((crossing_matching_reserve_card f P U hPU).trans_le
    (by simpa only [hL] using hU)) _)⟩

end OverfullWork.ChenShan
