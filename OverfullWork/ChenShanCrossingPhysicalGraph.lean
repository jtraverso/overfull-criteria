module

public import OverfullWork.ChenShanBipartiteRange
public import OverfullWork.ChenShanCrossingPackingSample

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

variable {V : Type*}

/-- The crossing edges of the ambient graph on the two prescribed shores. -/
noncomputable def crossingPhysicalEdges (G : SimpleGraph V) (A B : Finset V) :
    Finset (↥A × ↥B) :=
  univ.filter (fun p => G.Adj p.1.val p.2.val)

@[simp] theorem mem_crossingPhysicalEdges (G : SimpleGraph V) (A B : Finset V)
    (x : ↥A) (y : ↥B) :
    (x,y) ∈ crossingPhysicalEdges G A B ↔ G.Adj x.val y.val := by
  simp [crossingPhysicalEdges]

variable [Fintype V] [DecidableEq V]

private theorem card_left_neighbours_map (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (S : Finset ↥A) (y : ↥B) :
    (S.filter (fun x => (x,y) ∈ crossingPhysicalEdges G A B)).card =
      neighboursIn G (S.map (Function.Embedding.subtype (· ∈ A))) y.val := by
  let inc := Function.Embedding.subtype (· ∈ A)
  rw [neighboursIn_eq_filter_card, ← card_map inc]
  congr 1
  ext v
  simp only [mem_map,mem_filter,mem_crossingPhysicalEdges]
  exact ⟨fun ⟨x,⟨hx,hxy⟩,he⟩ => ⟨⟨x,hx,he⟩,he ▸ hxy.symm⟩,
    fun ⟨⟨x,hx,he⟩,hyv⟩ => ⟨x,⟨hx,(he.symm ▸ hyv).symm⟩,he⟩⟩

theorem crossingPhysicalEdges_column (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (y : ↥B) :
    (crossingColumn (crossingPhysicalEdges G A B) y).card = neighboursIn G A y.val := by
  have hMap : (univ : Finset ↥A).map (Function.Embedding.subtype (· ∈ A)) = A := by
    ext v
    simp only [mem_map,mem_univ,true_and]
    exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun hv => ⟨⟨v,hv⟩,rfl⟩⟩
  have hCount := card_left_neighbours_map G A B univ y
  rw [hMap] at hCount
  have hEq : crossingColumn (crossingPhysicalEdges G A B) y =
      (univ : Finset ↥A).filter (fun x => (x,y) ∈ crossingPhysicalEdges G A B) := by
    ext x
    simp only [mem_crossingColumn,mem_filter,mem_univ,true_and]
  exact (congrArg Finset.card hEq).trans hCount

theorem crossingPhysicalEdges_row (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (x : ↥A) :
    (crossingRow (crossingPhysicalEdges G A B) x).card = neighboursIn G B x.val := by
  have hSwap :
      crossingRow (crossingPhysicalEdges G A B) x =
        crossingColumn (crossingPhysicalEdges G B A) x := by
    ext y
    simp only [mem_crossingRow,mem_crossingColumn,mem_crossingPhysicalEdges]
    exact ⟨Adj.symm,Adj.symm⟩
  rw [hSwap,crossingPhysicalEdges_column]


theorem crossingPhysicalEdges_row_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (x : ↥A) (h : ∀ y, G.Adj x.val y → y ∈ B) :
    (crossingRow (crossingPhysicalEdges G A B) x).card = G.degree x.val := by
  rw [crossingPhysicalEdges_row,neighboursIn_eq_filter_card,← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [mem_filter,mem_neighborFinset]
  exact ⟨And.right,fun hy => ⟨h y hy,hy⟩⟩

theorem crossingPhysicalEdges_column_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (y : ↥B) (h : ∀ x, G.Adj y.val x → x ∈ A) :
    (crossingColumn (crossingPhysicalEdges G A B) y).card = G.degree y.val := by
  rw [crossingPhysicalEdges_column,neighboursIn_eq_filter_card,← card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp only [mem_filter,mem_neighborFinset]
  exact ⟨And.right,fun hx => ⟨h x hx,hx⟩⟩

/-- Transport forward robust expansion to the exact edge set used
by the crossing matching theorem. Both shores retain their physical vertices. -/
theorem crossingPhysicalEdges_expands (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (ν τ : ℝ) (hSize : A.card = B.card) (hExpand : ExpandsToReal G A B ν τ) :
    CrossingExpandsReal (crossingPhysicalEdges G A B) ν τ := by
  intro S hLo hHi
  let inc := Function.Embedding.subtype (· ∈ A)
  let S' := S.map inc
  have hS : S' ⊆ A := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    exact x.property
  have hCard : S'.card = S.card := card_map _
  have hA : Fintype.card ↥A = A.card := Fintype.card_coe A
  rw [hA] at hLo hHi
  have hExpand' := hExpand S' hS (by rwa [hCard]) (by rwa [hCard])
  rw [hCard,← hSize,← hA] at hExpand'
  have hN : ((univ : Finset ↥B).filter (fun y =>
      ν*(Fintype.card ↥A:ℝ) ≤ ((S.filter (fun x => (x,y) ∈ crossingPhysicalEdges G A B)).card:ℝ))).map
      (Function.Embedding.subtype (· ∈ B)) = robustNeighbourhoodIn G ν B S' := by
    ext v
    simp only [mem_map, mem_filter, mem_univ, true_and, robustNeighbourhoodIn,
      card_left_neighbours_map, hA, ← hSize]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hv,hn⟩
      exact ⟨⟨v,hv⟩,hn,rfl⟩
  rw [← hN,card_map] at hExpand'
  convert hExpand' using 3
  ext y
  simp only [mem_filter,mem_univ,true_and]
  apply iff_of_eq
  congr 3
  ext x
  simp only [mem_filter]

/-- Use the bounded-degree deletion before shrinking the set-size
range. The expansion and minimum degree are those of the same
physical crossing graph read by the matching packer. -/
theorem crossingPhysicalEdges_after_deletion
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (A B : Finset V) (α ν τ p : ℝ)
    (hSize : A.card = B.card) (hα : 0 < α) (hαOne : α ≤ 1)
    (hν : 0 < ν) (hτ : 0 < τ) (hp : 0 < p) (hτα : τ < α/16)
    (hForward : ∀ x ∈ A, α*(B.card:ℝ) ≤ (neighboursIn G B x:ℝ))
    (hBackward : ∀ y ∈ B, α*(A.card:ℝ) ≤ (neighboursIn G A y:ℝ))
    (hExpand : ExpandsToReal G A B ν τ)
    (hDelete : ∀ v ∈ A ∪ B, (F.degree v:ℝ) ≤ (min α ν/2)*(B.card:ℝ)) :
    let σ := min τ (p*α/200)
    let μ := min (ν/2) (α*σ/8)
    0 < μ ∧ μ ≤ σ ∧ σ < p*α/100 ∧
      CrossingExpandsReal (crossingPhysicalEdges (G \ F) A B) μ σ := by
  intro σ μ
  have hLoss (v : V) (hv : v ∈ A ∪ B) :
      (F.degree v:ℝ) ≤ (α/2)*(B.card:ℝ) ∧ (F.degree v:ℝ) ≤ (ν/2)*(B.card:ℝ) := by
    have h := hDelete v hv
    exact ⟨h.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left α ν]) (by positivity)),
      h.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right α ν]) (by positivity))⟩
  have hExp := expandsToReal_after_edge_deletion G A B ν (ν/2) τ F (by linarith)
    (fun y hy => by simpa only [show ν-ν/2 = ν/2 by ring] using (hLoss y (mem_union_right _ hy)).2) hExpand
  have hDegree (S : Finset V) (v : V) (hS : S.card = B.card) (hv : v ∈ A ∪ B)
      (hD : α*(S.card:ℝ) ≤ (neighboursIn G S v:ℝ)) :
      (α/2)*(S.card:ℝ) ≤ (neighboursIn (G \ F) S v:ℝ) := by
    have hDelete' := (hLoss v hv).1
    rw [← hS] at hDelete'
    have hBound : (neighboursIn G S v:ℝ) ≤ (neighboursIn (G \ F) S v:ℝ)+(F.degree v:ℝ) := by
      exact_mod_cast neighboursIn_le_sdiff_add_degree G F S v
    linarith only [hD,hDelete',hBound]
  obtain ⟨hμ,hμσ,hσ,hExpand'⟩ := expandsToReal_for_small_matching_reserve
    (G \ F) A B α (ν/2) τ p hSize hα hαOne (by positivity) hτ hp hτα
    (fun x hx => hDegree B x rfl (mem_union_left _ hx) (hForward x hx))
    (fun y hy => hDegree A y hSize (mem_union_right _ hy) (hBackward y hy)) hExp
  exact ⟨hμ,hμσ,hσ,crossingPhysicalEdges_expands (G \ F) A B μ σ hSize hExpand'⟩

end OverfullWork.ChenShan
