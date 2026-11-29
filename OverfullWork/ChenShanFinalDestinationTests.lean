module

public import OverfullWork.ChenShanLabelledCoarseChanges
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion
open scoped Classical

/-- After moves and any subsequent repartition inside the coarse
clusters, every added vertex has either an insertion certificate
or the certificate of an incoming transfer. -/
theorem added_vertices_pass_destination_tests {V K I M : Type*} [Fintype K]
    (clean final : K → Finset V)
    (B C : I → Finset V) (parent : I → K)
    (dst : M → I) (moved : M → V) (tested : V → K → Prop)
    (hCover : ∀ a x, x ∈ final a → ∃ i, parent i = a ∧ x ∈ C i)
    (hArrivals : ∀ i x, x ∈ C i \ B i → ∃ e, dst e = i ∧ moved e = x)
    (hInserted : ∀ i x, x ∈ B i → x ∉ clean (parent i) → tested x (parent i))
    (hMoved : ∀ e, tested (moved e) (parent (dst e)))
    (owner : V → K) (hOwner : ∀ a x, x ∈ final a → owner x = a) :
    ∀ x ∈ coarseAdded clean final, tested x (owner x) := by
  intro x hx
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
  obtain ⟨hFinal,hForeign⟩ := mem_sdiff.mp ha
  rw [hOwner a x hFinal]
  obtain ⟨i,hi,hxC⟩ := hCover a x hFinal
  by_cases hxB : x ∈ B i
  · exact hi ▸ hInserted i x hxB (by rwa [hi])
  · obtain ⟨e,he,hxMoved⟩ := hArrivals i x (mem_sdiff.mpr ⟨hxC,hxB⟩)
    simpa only [he,hi,hxMoved] using hMoved e

/-- Use the insertion and transfer tests on the actual moves to
produce the local rounded tests consumed by
`labelled_product_refinement_rounded_capacity`. The predicate on
required pairs is evaluated using the final coarse-cluster owner. -/
theorem added_vertices_pass_rounded_product_tests {V K I M L Q : Type*} [Fintype K]
    (G : SimpleGraph V) (clean final : K → Finset V)
    (B C : I → Finset V) (parent : I → K) (dst : M → I) (moved : M → V)
    (owner : V → K) (hOwner : ∀ a x, x ∈ final a → owner x = a)
    (required : K → K → Prop) (O : L → K × Q → Finset V)
    (size : L → ℕ) (loss : L → K × Q → ℕ) (d : ℝ)
    (hCover : ∀ a x, x ∈ final a → ∃ i, parent i = a ∧ x ∈ C i)
    (hArrivals : ∀ i x, x ∈ C i \ B i → ∃ e, dst e = i ∧ moved e = x)
    (hInserted : ∀ i x, x ∈ B i → x ∉ clean (parent i) →
      ∀ b q, required (parent i) b → ∀ l,
        ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card)
    (hMoved : ∀ e b q, required (parent (dst e)) b → ∀ l,
      ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj (moved e))).card) :
    ∀ x ∈ coarseAdded clean final, ∀ b q, required (owner x) b → ∀ l,
      ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card :=
  added_vertices_pass_destination_tests clean final B C parent dst moved
    (fun x a => ∀ b q, required a b → ∀ l,
      ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card)
    hCover hArrivals hInserted hMoved owner hOwner

/-- A two-sided coarse degree test and a uniform cell refinement
give a two-sided degree test at the cell's scale. -/
theorem centered_cell_degree_of_coarse_test {V X : Type*}
    (profiles : X → Finset V) (P A : Finset V) (x : X) {l : ℕ} {η κ ρ : ℝ}
    (hl : 0 < l) (hSize : P.card = l*A.card) (hη : 0 ≤ η)
    (hThreshold : η+κ ≤ ρ)
    (hUniform : UniformProfileCell profiles P A l η)
    (hCoarse : |profileCount P (profiles x)-ρ*P.card| ≤ κ*P.card) :
    |profileCount A (profiles x)-ρ*A.card| ≤ (η*(ρ+κ)+κ)*A.card := by
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  have hSizeR : (P.card:ℝ) = l*A.card := by exact_mod_cast hSize
  have hRatio : (P.card:ℝ)/(l:ℝ) = A.card := by
    rw [hSizeR,mul_comm,mul_div_cancel_right₀ _ hlR.ne']
  have hLarge : η*P.card ≤ profileCount P (profiles x) := by
    have h := mul_le_mul_of_nonneg_right hThreshold (Nat.cast_nonneg (α := ℝ) P.card)
    rw [add_mul] at h
    linarith only [h,(abs_le.mp hCoarse).1]
  have hScaled :
      |profileCount P (profiles x)/(l:ℝ)-ρ*A.card| ≤ κ*A.card := by
    have h := div_le_div_of_nonneg_right hCoarse hlR.le
    rwa [← abs_of_pos hlR,← abs_div,sub_div,abs_of_pos hlR,mul_div_assoc,hRatio,mul_div_assoc,hRatio] at h
  have hUpper : profileCount P (profiles x)/(l:ℝ) ≤ (ρ+κ)*A.card := by
    rw [add_mul]
    linarith only [(abs_le.mp hScaled).2]
  calc
    _ ≤ |profileCount A (profiles x)-profileCount P (profiles x)/(l:ℝ)| +
        |profileCount P (profiles x)/(l:ℝ)-ρ*A.card| := abs_sub_le _ _ _
    _ ≤ η*((ρ+κ)*A.card)+κ*A.card :=
      add_le_add ((hUniform x hLarge).trans (mul_le_mul_of_nonneg_left hUpper hη)) hScaled
    _ = _ := by ring

/-- The coarse test can be supplied on the cleaned cluster. Uniformity
of the initial common refinement then supplies the original-degree
input of the oriented reserve construction. -/
theorem original_product_cell_degrees_of_coarse_tests
    {V K Q : Type*} [Fintype V] [Fintype Q] [Nonempty Q] (G : SimpleGraph V)
    (old : K → Q → Finset V) (m : K → ℕ)
    (hDis : ∀ b, Pairwise (fun q r => Disjoint (old b q) (old b r)))
    (hSize : ∀ b q, (old b q).card = m b)
    (U : Finset V) (owner : V → K) (required : K → K → Prop)
    (ρ : K → K → ℝ) (η κ εProduct : ℝ) (hη : 0 ≤ η)
    (hMargin : ∀ a b, required a b → η+κ ≤ ρ a b)
    (hBudget : ∀ a b, required a b → η*(ρ a b+κ)+κ ≤ εProduct)
    (hUniform : ∀ b q, UniformProfileCell (outProfile (retainedDigraph G))
      (univ.biUnion (old b)) (old b q) (Fintype.card Q) η)
    (hCoarse : ∀ x ∉ U, ∀ b, required (owner x) b →
      |(((univ.biUnion (old b)).filter (G.Adj x)).card:ℝ) -
        ρ (owner x) b*(univ.biUnion (old b)).card| ≤ κ*(univ.biUnion (old b)).card) :
    ∀ x ∉ U, ∀ b q, required (owner x) b →
      |(((old b q).filter (G.Adj x)).card:ℝ)-ρ (owner x) b*(old b q).card| ≤
        εProduct*(old b q).card := by
  intro x hx b q hr
  have hCount (S : Finset V) :
      profileCount S (outProfile (retainedDigraph G) x) = (S.filter (G.Adj x)).card := by
    unfold profileCount outProfile
    congr 2
    ext y
    change y ∈ S ∩ (univ.filter (G.Adj x)) ↔ y ∈ S.filter (G.Adj x)
    simp
  have hRatio : (univ.biUnion (old b)).card = Fintype.card Q*(old b q).card := by
    rw [card_biUnion (fun i _ j _ h => hDis b h)]
    simp [hSize]
  have h := centered_cell_degree_of_coarse_test (outProfile (retainedDigraph G))
    (univ.biUnion (old b)) (old b q) x Fintype.card_pos hRatio hη (hMargin _ _ hr)
    (hUniform b q) (by simpa only [hCount] using hCoarse x hx b hr)
  rw [hCount] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hBudget _ _ hr) (Nat.cast_nonneg _))

end OverfullWork.ChenShan
