module

public import OverfullWork.ChenShanCrossingPackingCounts
public import OverfullWork.EvenRegularOrientation

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion
open scoped Classical

variable {L R : Type*} [Fintype L] [Fintype R]

/-- The simple graph read from an ordered crossing edge set. -/
def crossingSimpleGraph (G : Finset (L × R)) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl x, .inr y => (x,y) ∈ G
    | .inr y, .inl x => (x,y) ∈ G
    | _, _ => False
  symm := ⟨by rintro (x | y) (z | w) h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

theorem crossingSimpleGraph_left_degree (G : Finset (L × R)) (x : L) :
    (crossingSimpleGraph G).degree (.inl x) = (crossingRow G x).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← card_map (Function.Embedding.inr : R ↪ L ⊕ R)]
  congr 1
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  rcases z with z | z <;> simp [crossingSimpleGraph]

theorem crossingSimpleGraph_right_degree (G : Finset (L × R)) (y : R) :
    (crossingSimpleGraph G).degree (.inr y) = (crossingColumn G y).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← card_map (Function.Embedding.inl : L ↪ L ⊕ R)]
  congr 1
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  rcases z with z | z <;> simp [crossingSimpleGraph]

/-- The crossing packing history gives the regular ordinary remainder
of §5.1.6. The degree hypotheses are the two shore forms of (5.15). -/
theorem CrossingMatchingHistory.oriented_remainder {I : Type*}
    {X : I → Finset L} {Y : I → Finset R} {G : Finset (L × R)} {S : Finset I}
    (H : CrossingMatchingHistory X Y (fun x y => (x,y) ∈ G) S) (r : ℕ)
    (hLeft : ∀ x, (crossingRow G x).card+(S.filter (fun i => x ∈ X i)).card = S.card+2*r)
    (hRight : ∀ y, (crossingColumn G y).card+(S.filter (fun i => y ∈ Y i)).card = S.card+2*r) :
    ∃ D : Digraph (L ⊕ R), IsOrientationOf D (crossingSimpleGraph (G \ H.used)) ∧
      (∀ v, inDegree D v = r ∧ outDegree D v = r) := by
  obtain ⟨hRow,hCol⟩ := crossing_history_incidence_counts S X Y H.matching H.disjoint
  have hReg (v : L ⊕ R) : (crossingSimpleGraph (G \ H.used)).degree v = 2*r := by
    cases v with
    | inl x =>
      rw [crossingSimpleGraph_left_degree]
      have hEq : crossingRow (G \ H.used) x = crossingRow G x \ crossingRow H.used x := by
        ext y; simp only [mem_crossingRow,mem_sdiff]
      have hSub : crossingRow H.used x ⊆ crossingRow G x :=
        fun _ h => mem_crossingRow.mpr (H.used_supported (mem_crossingRow.mp h))
      have h := card_sdiff_add_card_eq_card hSub
      have hUsed : (crossingRow H.used x).card+(S.filter (fun i => x ∈ X i)).card = S.card := hRow x
      rw [hEq]
      have hl := hLeft x
      omega
    | inr y =>
      rw [crossingSimpleGraph_right_degree]
      have hEq : crossingColumn (G \ H.used) y = crossingColumn G y \ crossingColumn H.used y := by
        ext x; simp only [mem_crossingColumn,mem_sdiff]
      have hSub : crossingColumn H.used y ⊆ crossingColumn G y :=
        fun _ h => mem_crossingColumn.mpr (H.used_supported (mem_crossingColumn.mp h))
      have h := card_sdiff_add_card_eq_card hSub
      have hUsed : (crossingColumn H.used y).card+(S.filter (fun i => y ∈ Y i)).card = S.card := hCol y
      rw [hEq]
      have hr := hRight y
      omega
  obtain ⟨D,hD,hd⟩ := exists_balanced_even_regular_orientation _ r hReg
  exact ⟨D,hD,fun v => ⟨(hd v).2,(hd v).1⟩⟩

end OverfullWork.ChenShan
