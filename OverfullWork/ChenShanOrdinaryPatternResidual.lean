module

public import OverfullWork.ChenShanOrdinaryPatternSelection

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] [Nonempty I]

theorem exceptional_star_test_eq_ordinary_pattern_whole_cut (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (Y : Finset V)
    (hY : Y ∈ clusterCutTests (exceptionalStarCoreLabel U)) :
    ∃ S, ordinaryPatternWholeCut U S = Y := by
  obtain ⟨⟨A,B⟩,hAB,rfl⟩ := mem_image.mp hY
  have hB := mem_powerset.mp (mem_product.mp hAB).2
  let Z : Finset V := (univ.biUnion U)ᶜ
  let S : Finset (I ⊕ ↥Z) := univ.filter (Sum.elim (· ∈ A) (fun z => z.val ∈ B))
  refine ⟨S,?_⟩
  ext v
  by_cases hv : v ∈ Z
  · simp [ordinaryPatternWholeCut,S,ordinary_cut_label_of_exception U hv,clusterCutUnion,
      (exceptional_star_core_label_none U v).mpr hv]
  · change v ∉ (univ.biUnion U)ᶜ at hv
    obtain ⟨i,_,hvi⟩ := mem_biUnion.mp (by simpa using hv : v ∈ univ.biUnion U)
    have hCore := exceptional_star_core_label_eq U hDis i hvi
    have hNot : v ∉ B := by
      intro hb
      have he := (mem_filter.mp (hB hb)).2
      rw [hCore] at he
      exact Option.some_ne_none _ he
    simp [ordinaryPatternWholeCut,S,ordinary_cut_label_of_core U hDis i hvi,
      clusterCutUnion,hCore,hNot]

private theorem crossing_incidence_eq_of_cut_eq (G F : MultiGraph V)
    (hSub : ∀ e, F.mult e ≤ G.mult e) (Y : Finset V)
    (hCut : F.cutSize Y = G.cutSize Y) (v : V) :
    crossingIncidence F Y v = crossingIncidence G Y v := by
  have hRows (S : Finset V) (hEq : F.cutSize S = G.cutSize S) (hv : v ∈ S) :
      (∑ w ∈ Sᶜ, F.mult s(v,w)) = ∑ w ∈ Sᶜ, G.mult s(v,w) := by
    apply le_antisymm (sum_le_sum (fun _ _ => hSub _))
    by_contra! hlt
    have hStrict : F.cutSize S < G.cutSize S :=
      sum_lt_sum (fun _ _ => sum_le_sum (fun _ _ => hSub _)) ⟨v,hv,hlt⟩
    exact (ne_of_lt hStrict) hEq
  by_cases hv : v ∈ Y
  · simpa only [crossingIncidence,ite_eq_left hv] using hRows Y hCut hv
  · have hCompl := hCut
    rw [← F.cutSize_compl Y,← G.cutSize_compl Y] at hCompl
    simpa only [crossingIncidence,ite_eq_right hv,compl_compl] using
      hRows Yᶜ hCompl (mem_compl.mpr hv)

/-- The whole-cut bounds suffice for the last odd-cut test of Lemma 5.27
once small residual cuts are localized and the selected colors are realized. -/
theorem ordinary_pattern_residual_no_odd_overfull (G F : MultiGraph V)
    (U : I → Finset V) (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (k h a : ℕ) (hG : G.IsRegularOfDegree k) (hF : F.IsRegularOfDegree h)
    (hBase : G.NoOddOverfull k) (hSub : ∀ e, F.mult e ≤ G.mult e)
    (hLocal : ∀ X, Odd X.card → F.cutSize X < h →
      (∑ i, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card) ≤ 1)
    (hOdd : ∀ S, Odd (ordinaryPatternWholeCut U S).card →
      h ≤ F.cutSize (ordinaryPatternWholeCut U S))
    (hEven : ∀ S, Even (ordinaryPatternWholeCut U S).card →
      2 * a ≤ F.cutSize (ordinaryPatternWholeCut U S) ∨
        F.cutSize (ordinaryPatternWholeCut U S) = G.cutSize (ordinaryPatternWholeCut U S))
    (hExterior : ∀ S v, v ∈ univ.biUnion U → crossingIncidence F (ordinaryPatternWholeCut U S) v ≤ a) :
    F.NoOddOverfull h := by
  intro X hX
  by_contra! hBad
  have hSmall := (F.odd_overfull_iff_small_cut hF X hX).mp hBad
  rcases exceptional_star_odd_cut_is_test U hDis X hX (hLocal X hX hSmall) with
    hTest | ⟨Y,hTest,hEvenY,v,hv,rfl⟩
  · obtain ⟨S,rfl⟩ := exceptional_star_test_eq_ordinary_pattern_whole_cut U hDis X hTest
    exact (not_lt_of_ge (hOdd S hX)) hSmall
  · obtain ⟨S,rfl⟩ := exceptional_star_test_eq_ordinary_pattern_whole_cut U hDis Y hTest
    have hFlip := toggle_cut_identity F hF (ordinaryPatternWholeCut U S) v
    rcases hEven S hEvenY with hWide | hSame
    · have hInc := hExterior S v hv
      omega
    · have hInc := crossing_incidence_eq_of_cut_eq G F hSub _ hSame v
      have hOld := toggle_cut_identity G hG (ordinaryPatternWholeCut U S) v
      have hSafe : k ≤ G.cutSize (toggleCutVertex (ordinaryPatternWholeCut U S) v) := by
        by_contra! hLt
        exact (not_lt_of_ge (hBase _ hX)) ((G.odd_overfull_iff_small_cut hG _ hX).mpr hLt)
      omega

/-- Once the chosen colors have the pattern crossing counts, their
rounded numerical bounds are bounds for the graph after deletion. -/
theorem ordinary_pattern_residual_cut_bounds (G F : MultiGraph V)
    (U : I → Finset V)
    (count : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V) → ℕ)
    (k h a : ℕ) (p₀ : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V)) (r₀ : ℕ)
    (hDegree : h + ∑ p, count p = k)
    (hCuts : ∀ S, F.cutSize (ordinaryPatternWholeCut U S) +
      ∑ p, count p * p.cutCrossings S = G.cutSize (ordinaryPatternWholeCut U S)) :
    let bound := patternResidualCut (fun S p => p.cutCrossings S)
      (fun S => (G.cutSize (ordinaryPatternWholeCut U S) : ℝ)) count
    (∀ S, Odd (ordinaryPatternWholeCut U S).card → (k : ℝ) - ∑ p, (count p : ℝ) ≤ bound S) →
    (∀ S, Even (ordinaryPatternWholeCut U S).card →
      (2 : ℝ)*a ≤ bound S ∨ ∀ p, 0 < count p → p.cutCrossings S = 0) →
    (∀ S, (r₀ : ℝ) * p₀.cutCrossings S ≤ bound S) →
    (∀ S, Odd (ordinaryPatternWholeCut U S).card → h ≤ F.cutSize (ordinaryPatternWholeCut U S)) ∧
    (∀ S, Even (ordinaryPatternWholeCut U S).card →
      2 * a ≤ F.cutSize (ordinaryPatternWholeCut U S) ∨
        F.cutSize (ordinaryPatternWholeCut U S) = G.cutSize (ordinaryPatternWholeCut U S)) ∧
    (∀ S, r₀ * p₀.cutCrossings S ≤ F.cutSize (ordinaryPatternWholeCut U S)) := by
  intro bound hOdd hEven hReserve
  have hEq (S) : bound S = F.cutSize (ordinaryPatternWholeCut U S) := by
    have he : (F.cutSize (ordinaryPatternWholeCut U S) : ℝ) +
        ∑ p, (count p : ℝ) * p.cutCrossings S = G.cutSize (ordinaryPatternWholeCut U S) := by
      exact_mod_cast hCuts S
    change (G.cutSize (ordinaryPatternWholeCut U S) : ℝ) -
      ∑ p, (count p : ℝ) * p.cutCrossings S = _
    linarith only [he]
  refine ⟨?_,?_,?_⟩
  · intro S hS
    have hd : (h : ℝ) + ∑ p, (count p : ℝ) = k := by exact_mod_cast hDegree
    have hb := hOdd S hS
    rw [hEq] at hb
    have hh : (h : ℝ) ≤ F.cutSize (ordinaryPatternWholeCut U S) := by linarith only [hd,hb]
    exact_mod_cast hh
  · intro S hS
    rcases hEven S hS with hWide | hThin
    · rw [hEq] at hWide
      exact Or.inl (by exact_mod_cast hWide)
    · have hz : (∑ p, count p * p.cutCrossings S) = 0 := by
        apply sum_eq_zero
        intro p _
        by_cases hp : 0 < count p
        · simp [hThin p hp]
        · simp [Nat.eq_zero_of_not_pos hp]
      exact Or.inr (by simpa [hz] using hCuts S)
  · intro S
    have hR := hReserve S
    rw [hEq] at hR
    exact_mod_cast hR

end OverfullWork.ChenShan
