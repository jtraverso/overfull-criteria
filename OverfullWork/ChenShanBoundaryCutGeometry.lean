module

public import OverfullWork.ChenShanOrdinaryCoreCutLocalization
public import OverfullWork.ChenShanBoundaryPatternSelection
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical symmDiff

variable {V : Type*} [Fintype V]

private theorem ordinary_core_shore_card (S X : Finset V) :
    (ordinaryCoreShore S X).card = (S ∩ X).card := by
  apply card_bij (fun v _ => v.val)
  · intro v hv
    exact mem_inter.mpr ⟨v.property,(mem_filter.mp hv).2⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro v hv
    obtain ⟨hvS,hvX⟩ := mem_inter.mp hv
    exact ⟨⟨v,hvS⟩,mem_filter.mpr ⟨mem_univ _,hvX⟩,rfl⟩

private theorem ordinary_core_shore_compl_card (S X : Finset V) :
    (ordinaryCoreShore S X)ᶜ.card = (S \ X).card := by
  have hEq : (ordinaryCoreShore S X)ᶜ = ordinaryCoreShore S Xᶜ := by
    ext v
    simp [ordinaryCoreShore]
  rw [hEq,ordinary_core_shore_card]
  congr 1
  ext v
  simp

/-- Choose the majority shore of each core and retain the exceptional
vertices of the given shore. The difference consists exactly of the
vertices on the two smaller core shores. -/
theorem boundary_whole_shore_majority (A B X : Finset V) (hAB : Disjoint A B) :
    ∃ x : BoundaryWholeCut ↥((A ∪ B)ᶜ : Finset V),
      let W := boundaryWholeShore A B x
      (X ∆ W) ⊆ A ∪ B ∧
      (X ∆ W).card =
        min (ordinaryCoreShore A X).card (ordinaryCoreShore A X)ᶜ.card +
        min (ordinaryCoreShore B X).card (ordinaryCoreShore B X)ᶜ.card := by
  let majority (S : Finset V) := decide ((S \ X).card ≤ (S ∩ X).card)
  let small (S : Finset V) := if majority S then S \ X else S ∩ X
  let E := univ.filter (fun z : ↥((A ∪ B)ᶜ : Finset V) => z.val ∈ X)
  let x : BoundaryWholeCut ↥((A ∪ B)ᶜ : Finset V) := (majority A,majority B,E)
  let W := boundaryWholeShore A B x
  have hSmall (S : Finset V) : small S ⊆ S := by
    unfold small
    split
    · exact sdiff_subset
    · exact inter_subset_left
  have hCard (S : Finset V) : (small S).card =
      min (ordinaryCoreShore S X).card (ordinaryCoreShore S X)ᶜ.card := by
    rw [ordinary_core_shore_card,ordinary_core_shore_compl_card]
    by_cases h : (S \ X).card ≤ (S ∩ X).card
    · simp only [small,majority,decide_eq_true_eq,h,ite_true,min_eq_right h]
    · simp only [small,majority,decide_eq_true_eq,h,ite_false,min_eq_left (le_of_not_ge h)]
  obtain ⟨hA,hB,hT⟩ := boundary_whole_shore_membership A B hAB x
  have hCore (S : Finset V) (v : V) (hv : v ∈ S) (hW : v ∈ W ↔ majority S = true) :
      v ∈ X ∆ W ↔ v ∈ small S := by
    simp only [mem_symmDiff,hW,small]
    cases hh : majority S <;> simp [hh,hv]
  have hEq : X ∆ W = small A ∪ small B := by
    ext v
    by_cases hvA : v ∈ A
    · have hn : v ∉ small B := fun h => Finset.disjoint_left.mp hAB hvA (hSmall B h)
      simpa only [mem_union,hn,or_false] using hCore A v hvA (hA v hvA)
    · by_cases hvB : v ∈ B
      · have hn : v ∉ small A := fun h => hvA (hSmall A h)
        simpa only [mem_union,hn,false_or] using hCore B v hvB (hB v hvB)
      · let z : ↥((A ∪ B)ᶜ : Finset V) := ⟨v,mem_compl.mpr (fun h => (mem_union.mp h).elim hvA hvB)⟩
        have hh : z ∈ (univ.filter (fun w : ↥((A ∪ B)ᶜ : Finset V) => w.val ∈ W)) ↔ z ∈ E := by
          rw [hT]
        have he : v ∈ W ↔ v ∈ X := by
          simpa only [E,mem_filter,mem_univ,true_and] using hh
        have hnA : v ∉ small A := fun h => hvA (hSmall A h)
        have hnB : v ∉ small B := fun h => hvB (hSmall B h)
        simp [mem_symmDiff,he,hnA,hnB]
  refine ⟨x,?_⟩
  change X ∆ W ⊆ A ∪ B ∧ _
  rw [hEq,card_union_of_disjoint
    (disjoint_of_subset_left (hSmall A) (disjoint_of_subset_right (hSmall B) hAB)),hCard,hCard]
  exact ⟨union_subset_union (hSmall A) (hSmall B),rfl⟩

/-- The localization conclusion of Lemma 3.17 puts an odd cut among
the whole shores and their single core-vertex changes. -/
theorem boundary_odd_cut_is_standard (A B X : Finset V) (hAB : Disjoint A B)
    (hOdd : Odd X.card)
    (hNear : min (ordinaryCoreShore A X).card (ordinaryCoreShore A X)ᶜ.card +
      min (ordinaryCoreShore B X).card (ordinaryCoreShore B X)ᶜ.card ≤ 1) :
    ∃ x : BoundaryWholeCut ↥((A ∪ B)ᶜ : Finset V),
      let W := boundaryWholeShore A B x
      X = W ∨ Even W.card ∧
        ∃ v ∈ A ∪ B, X = if v ∈ W then W.erase v else insert v W := by
  obtain ⟨x,hSub,hSize⟩ := boundary_whole_shore_majority A B X hAB
  let W := boundaryWholeShore A B x
  change X ∆ W ⊆ A ∪ B at hSub
  have hK : (X ∆ W).card ≤ 1 := hSize.trans_le hNear
  refine ⟨x,?_⟩
  change X = W ∨ Even W.card ∧ _
  by_cases h : (X ∆ W).card = 0
  · exact Or.inl (symmDiff_eq_empty.mp (card_eq_zero.mp h))
  · obtain ⟨v,hv⟩ := card_eq_one.mp (show (X ∆ W).card = 1 by omega)
    have hm : v ∈ A ∪ B := hSub (hv ▸ mem_singleton_self v)
    have hx : X = if v ∈ W then W.erase v else insert v W := by
      ext u
      have hu : u ∈ X ∧ u ∉ W ∨ u ∈ W ∧ u ∉ X ↔ u = v := by
        rw [← mem_symmDiff,hv,mem_singleton]
      by_cases hV : v ∈ W
      · rw [ite_eq_left hV,mem_erase]
        by_cases hUV : u = v
        · subst u
          simp only [hV,not_true_eq_false,and_false,true_and,false_or,iff_true] at hu
          simp [hu]
        · simp only [hUV,not_false_eq_true,iff_false] at hu ⊢
          tauto
      · rw [ite_eq_right hV,mem_insert]
        by_cases hUV : u = v
        · subst u
          simp [hV] at hu
          simp [hu]
        · simp only [hUV,iff_false] at hu ⊢
          tauto
    refine Or.inr ⟨?_,v,hm,hx⟩
    by_cases hvW : v ∈ W
    · rw [ite_eq_left hvW] at hx
      rw [hx,card_erase_of_mem hvW,Nat.odd_iff] at hOdd
      have hp : 0 < W.card := card_pos.mpr ⟨v,hvW⟩
      rw [Nat.even_iff]
      omega
    · rw [ite_eq_right hvW] at hx
      rw [hx,card_insert_of_notMem hvW,Nat.odd_iff] at hOdd
      rw [Nat.even_iff]
      omega

/-- Standard odd cuts suffice for the no-overfull inequality once
the residual core degrees and the explicit localization margins hold. -/
theorem boundary_no_odd_overfull_of_standard_cuts (G : MultiGraph V)
    (A B : Finset V) (hAB : Disjoint A B) (k a : ℕ)
    (hk : 0 < k) (ha : 10 * a ≤ k) (hReg : G.IsRegularOfDegree k)
    (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : τ ≤ 1/2)
    (hCore : ∀ d : Bool, let S := if d then B else A
      let Q := G.supportGraph.induce (S : Set V)
      S.Nonempty → (∀ v, k - a ≤ Q.degree v) ∧ ExpandsInside Q ν τ univ ∧
        τ * S.card ≤ (k : ℝ) / 10 ∧ (k : ℝ) < (ν * S.card)^2)
    (hStandard : ∀ x : BoundaryWholeCut ↥((A ∪ B)ᶜ : Finset V),
      let W := boundaryWholeShore A B x
      (Odd W.card → k ≤ G.cutSize W) ∧
      (Even W.card → ∀ v ∈ A ∪ B, k ≤ G.cutSize (if v ∈ W then W.erase v else insert v W))) :
    G.NoOddOverfull k := by
  intro X hOdd
  by_contra! hBad
  have hCut := (G.odd_overfull_iff_small_cut hReg X hOdd).mp hBad
  let S (d : Bool) := if d then B else A
  let Q (d : Bool) := G.supportGraph.induce (S d : Set V)
  let cores := univ.filter (fun d => (S d).Nonempty)
  have hDis : ∀ d ∈ cores, ∀ e ∈ cores, d ≠ e → Disjoint (S d) (S e) := by
    intro d _ e _ h
    cases d <;> cases e
    · exact (h rfl).elim
    · exact hAB
    · exact hAB.symm
    · exact (h rfl).elim
  have hParts (d : Bool) (hd : d ∈ cores) :=
    hCore d (show (S d).Nonempty from (mem_filter.mp hd).2)
  have hSum := ordinary_core_cut_localization G cores S Q hDis (fun _ _ => le_rfl)
    k a 0 hk ha (by simp) ν τ hν hτ (fun d hd => (hParts d hd).1)
    (fun d hd => (hParts d hd).2.1) (fun d hd => (hParts d hd).2.2.1)
    (fun d hd => by simpa only [Nat.cast_zero,add_zero] using (hParts d hd).2.2.2)
    X (by simpa only [add_zero] using hCut.le)
  let small (d : Bool) := min (ordinaryCoreShore (S d) X).card (ordinaryCoreShore (S d) X)ᶜ.card
  have hSum' : (∑ d ∈ cores, small d) = small false + small true := by
    change (∑ d ∈ univ.filter (fun d => (S d).Nonempty), small d) = _
    rw [sum_filter]
    have hTest (d : Bool) : (if (S d).Nonempty then small d else 0) = small d := by
      by_cases h : (S d).Nonempty
      · simp [h]
      · have hZero : (ordinaryCoreShore (S d) X).card = 0 := by
          apply card_eq_zero.mpr
          apply filter_eq_empty_iff.mpr
          intro v _ _
          exact h ⟨v.val,v.property⟩
        simp [small,h,hZero]
    simp_rw [hTest]
    rw [Fintype.univ_bool,sum_pair (by decide : true ≠ false),add_comm]
  change (∑ d ∈ cores, small d) ≤ 1 at hSum
  rw [hSum'] at hSum
  obtain ⟨x,hx⟩ := boundary_odd_cut_is_standard A B X hAB hOdd hSum
  rcases hx with hEq | ⟨hEven,v,hv,hEq⟩
  · rw [hEq] at hOdd hCut
    exact hCut.not_ge ((hStandard x).1 hOdd)
  · rw [hEq] at hCut
    exact hCut.not_ge ((hStandard x).2 hEven v hv)

end OverfullWork.ChenShan
