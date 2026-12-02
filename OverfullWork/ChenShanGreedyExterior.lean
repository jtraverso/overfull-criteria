module

public import ShannonColouring.Defs
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace OverfullWork.ChenShan

open Finset ShannonColouring
open scoped Classical

/-- The final greedy step of Lemma 5.15. A partial coloring of the
labelled exterior copies extends while retaining its colors, if every
uncolored edge has two endpoints of sufficiently small total degree. -/
theorem extend_greedy_exterior_colouring {V X : Type*} [Fintype X] [DecidableEq V]
    (ends : X → V × V) (S : Finset X) (a k : ℕ) (c : X → Fin k)
    (hProper : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∃ v, Incident ends i v ∧ Incident ends j v) → c i ≠ c j)
    (hDegree : ∀ e ∉ S, degree ends (ends e).1 ≤ a ∧ degree ends (ends e).2 ≤ a)
    (hk : 2*(a-1) < k) :
    ∃ d : X → Fin k, (∀ i ∈ S, d i = c i) ∧ IsProperEdgeColouring ends d := by
  let ProperOn (P : Finset X) (d : X → Fin k) :=
    ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (∃ v, Incident ends i v ∧ Incident ends j v) → d i ≠ d j
  have hExtend (P : Finset X) (d : X → Fin k) (hP : ProperOn P d)
      (e : X) (he : e ∉ P) (heS : e ∉ S) :
      ∃ f, ProperOn (insert e P) f ∧ ∀ i ∈ P, f i = d i := by
    let u := (ends e).1
    let v := (ends e).2
    let occupied (w : V) := (P.filter (fun i => Incident ends i w)).image d
    have hCount (w : V) (hw : Incident ends e w) (ha : degree ends w ≤ a) :
        (occupied w).card ≤ a-1 := by
      let T := (univ : Finset X).filter (fun i => Incident ends i w)
      have hT : T.card = degree ends w := by
        unfold degree
        congr 1
        ext i
        constructor
        · intro hi
          exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
        · intro hi
          exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
      have heT : e ∈ T := mem_filter.mpr ⟨mem_univ _,hw⟩
      have hSub : P.filter (fun i => Incident ends i w) ⊆ T.erase e := by
        intro i hi
        obtain ⟨hiP,hiE⟩ := mem_filter.mp hi
        exact mem_erase.mpr ⟨fun h => he (h ▸ hiP),mem_filter.mpr ⟨mem_univ _,hiE⟩⟩
      have hBound := (card_image_le (f := d)).trans (card_le_card hSub)
      rw [card_erase_of_mem heT,hT] at hBound
      exact hBound.trans (Nat.sub_le_sub_right ha _)
    obtain ⟨hu,hv⟩ := hDegree e heS
    have hCard : (occupied u ∪ occupied v).card < (univ : Finset (Fin k)).card := by
      rw [card_univ,Fintype.card_fin]
      exact ((card_union_le _ _).trans (by
        have h₁ := hCount u (Or.inl rfl) hu
        have h₂ := hCount v (Or.inr rfl) hv
        omega)).trans_lt hk
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card hCard
    let f (i : X) := if i = e then z else d i
    have hKeep (i : X) (hi : i ∈ P) : f i = d i := by
      have hne : i ≠ e := fun h => he (h ▸ hi)
      simp [f,hne]
    have hFree (i : X) (hi : i ∈ P)
        (hShare : ∃ w, Incident ends e w ∧ Incident ends i w) : z ≠ d i := by
      intro hz'
      obtain ⟨w,hew,hiw⟩ := hShare
      rcases hew with hw | hw
      · have hwu : Incident ends i u := by dsimp [u]; rwa [hw]
        have hiu : d i ∈ occupied u := mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hwu⟩,rfl⟩
        exact hz (hz'.symm ▸ mem_union_left _ hiu)
      · have hwv : Incident ends i v := by dsimp [v]; rwa [hw]
        have hiv : d i ∈ occupied v := mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hwv⟩,rfl⟩
        exact hz (hz'.symm ▸ mem_union_right _ hiv)
    refine ⟨f,?_,hKeep⟩
    intro i hi j hj hij hShare
    rcases mem_insert.mp hi with hi' | hi' <;> rcases mem_insert.mp hj with hj' | hj'
    · exact (hij (hi'.trans hj'.symm)).elim
    · subst i
      rw [show f e = z by simp [f],hKeep j hj']
      exact hFree j hj' hShare
    · subst j
      rw [hKeep i hi',show f e = z by simp [f]]
      exact (hFree i hi' (hShare.imp fun _ h => ⟨h.2,h.1⟩)).symm
    · rw [hKeep i hi',hKeep j hj']
      exact hP i hi' j hj' hij hShare
  have hBuild (T : Finset X) (hT : Disjoint T S) :
      ∃ d, ProperOn (S ∪ T) d ∧ ∀ i ∈ S, d i = c i := by
    induction T using Finset.induction_on with
    | empty => exact ⟨c,by simpa only [union_empty,ProperOn] using hProper,fun _ _ => rfl⟩
    | @insert e T heT ih =>
      have hDis := disjoint_insert_left.mp hT
      obtain ⟨d,hProperD,hFixed⟩ := ih hDis.2
      have he : e ∉ S ∪ T := fun h => (mem_union.mp h).elim hDis.1 heT
      obtain ⟨f,hProperF,hKeep⟩ := hExtend (S ∪ T) d hProperD e he hDis.1
      exact ⟨f,by simpa [union_insert] using hProperF,
        fun i hi => (hKeep i (mem_union_left _ hi)).trans (hFixed i hi)⟩
  obtain ⟨d,hd,hFixed⟩ := hBuild Sᶜ disjoint_compl_left
  rw [union_compl] at hd
  exact ⟨d,hFixed,fun i j hij hShare => hd i (mem_univ _) j (mem_univ _) hij hShare⟩

end OverfullWork.ChenShan
