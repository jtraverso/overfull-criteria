module

public import OverfullWork.ChenShanCrossingPackingStep

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

variable {L R : Type*} [Fintype L] [Fintype R]

/-- The finite iteration in Theorem 3.15, with a fixed reserve and
explicit degree and load bounds for every prefix. -/
theorem exists_crossing_packing_of_sampled_reserve
    (X : ℕ → Finset L) (Y : ℕ → Finset R) (G P : Finset (L × R))
    (m q cap sat r r' t : ℕ) (Δ p ε : ℝ) (b : ℕ → ℕ) (bound : ℕ → ℝ)
    (hL : Fintype.card L = m) (hR : Fintype.card R = m)
    (hBalance : ∀ s < q, (X s).card = (Y s).card)
    (hP : P ⊆ G) (hε : 0 ≤ ε)
    (hGL : ∀ x, |((crossingRow G x).card:ℝ)-Δ| ≤ ε)
    (hGR : ∀ y, |((crossingColumn G y).card:ℝ)-Δ| ≤ ε)
    (hPL : ∀ x, |((crossingRow P x).card:ℝ)-p*Δ| ≤ 2*ε)
    (hPR : ∀ y, |((crossingColumn P y).card:ℝ)-p*Δ| ≤ 2*ε)
    (hOmit : ∀ s < q, ((X s).card:ℝ) ≤ ε)
    (hAbsL : ∀ x, (((range q).filter fun i => x ∈ X i).card:ℝ) ≤ ε)
    (hAbsR : ∀ y, (((range q).filter fun i => y ∈ Y i).card:ℝ) ≤ ε)
    (hr' : 0 < r')
    (hExpand : ∀ W : Finset L, t ≤ W.card → W.card+t ≤ m →
      W.card+(r+cap) ≤ (univ.filter (fun y : R =>
        r+cap ≤ (W.filter fun x => (x,y) ∈ P).card)).card)
    (hStart : 0 ≤ bound 0)
    (hSat : ∀ s < q, bound s < (cap:ℝ)*(sat+1))
    (hPositive : ∀ s < q, 0 < (1-p)*Δ-(s:ℝ))
    (hDense : ∀ s < q, (sat:ℝ) ≤ (1-p)*Δ-(s:ℝ)-4*ε)
    (hHall : ∀ s < q, 8*ε*m+bound s < ((1-p)*Δ-(s:ℝ))*(b s+1))
    (hGrowth : ∀ s < q, bound s+(b s:ℝ)*(m/r'+4:ℕ) ≤ bound (s+1))
    (hRoom : ∀ s < q, (X s).card+2*sat+b s*(m/r'+4)+r' ≤ r)
    (hResL : ∀ s < q, ∀ x, t+(X s).card+2*sat+b s*(m/r'+4)+cap ≤ (crossingRow P x).card)
    (hResR : ∀ y, t+cap ≤ (crossingColumn P y).card) :
    ∃ H : CrossingMatchingHistory X Y (fun x y => (x,y) ∈ G) (range q),
      (∀ x, (crossingRow (H.used ∩ P) x).card ≤ cap) ∧
      (∀ y, (crossingColumn (H.used ∩ P) y).card ≤ cap) ∧
      ((H.used ∩ P).card:ℝ) ≤ bound q ∧
      ∀ W : Finset L, t ≤ W.card → W.card+t ≤ m →
        W.card+r ≤ (univ.filter (fun y : R =>
          r ≤ (W.filter fun x => (x,y) ∈ G \ H.used).card)).card := by
  have hHistory (s : ℕ) (hs : s ≤ q) :
      ∃ H : CrossingMatchingHistory X Y (fun x y => (x,y) ∈ G) (range s),
        (∀ x, (crossingRow (H.used ∩ P) x).card ≤ cap) ∧
        (∀ y, (crossingColumn (H.used ∩ P) y).card ≤ cap) ∧
          ((H.used ∩ P).card:ℝ) ≤ bound s := by
    induction s with
    | zero =>
      let E := (CrossingMatchingHistory.empty : CrossingMatchingHistory X Y
        (fun x y => (x,y) ∈ G) ∅)
      have hEmpty : E.used = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨i,_,_⟩ := mem_biUnion.mp he
        exact notMem_empty _ i.prop
      change ∃ H : CrossingMatchingHistory X Y (fun x y => (x,y) ∈ G) ∅, _
      exact ⟨E,by simp [hEmpty,crossingRow],by simp [hEmpty,crossingColumn],by simpa [hEmpty] using hStart⟩
    | succ s ih =>
      have hlt : s < q := by omega
      obtain ⟨H,hLeft,hRight,hBound⟩ := ih hlt.le
      have hAbsentL (x : L) : (((range s).filter fun i => x ∈ X i).card:ℝ) ≤ ε := by
        calc
          _ ≤ (((range q).filter fun i => x ∈ X i).card:ℝ) := by
            exact_mod_cast card_le_card (filter_subset_filter (fun i => x ∈ X i) (range_mono hlt.le))
          _ ≤ _ := hAbsL x
      have hAbsentR (y : R) : (((range s).filter fun i => y ∈ Y i).card:ℝ) ≤ ε := by
        calc
          _ ≤ (((range q).filter fun i => y ∈ Y i).card:ℝ) := by
            exact_mod_cast card_le_card (filter_subset_filter (fun i => y ∈ Y i) (range_mono hlt.le))
          _ ≤ _ := hAbsR y
      obtain ⟨f,hG,hDis,hNew⟩ :=
        CrossingMatchingHistory.exists_next_matching X Y G P (range s) s (notMem_range_self (n := s)) H
          m cap sat (b s) r r' t Δ p ε hL hR (hBalance s hlt) hP hε hGL hGR hPL hPR
          (hOmit s hlt) hAbsentL hAbsentR hLeft hRight
          (by exact_mod_cast hBound.trans_lt (hSat s hlt))
          (by simpa only [card_range] using hPositive s hlt)
          (by simpa only [card_range] using hDense s hlt)
          (by rw [card_range]; linarith only [hBound,hHall s hlt]) hr' (hRoom s hlt)
          (hResL s hlt) hResR hExpand
      rw [range_add_one]
      refine ⟨H.insert (notMem_range_self (n := s)) f hG hDis,hNew.1,hNew.2.1,?_⟩
      have hCast :
          (((H.insert (notMem_range_self (n := s)) f hG hDis).used ∩ P).card:ℝ) ≤
          ((H.used ∩ P).card:ℝ)+(b s:ℝ)*(m/r'+4:ℕ) := by exact_mod_cast hNew.2.2
      linarith only [hCast,hBound,hGrowth s hlt]
  obtain ⟨H,hLeft,hRight,hLoad⟩ := hHistory q le_rfl
  refine ⟨H,hLeft,hRight,hLoad,?_⟩
  have hRob := crossing_reserve_after_used_edges P H.used cap r t
    (by simpa only [hL] using hExpand) (by simpa only [inter_comm P H.used] using hRight)
  intro W hLo hHi
  apply (hRob W hLo (by rwa [hL])).trans
  apply card_le_card
  intro y hy
  refine mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hy).2).trans (card_le_card ?_)⟩
  intro x hx
  obtain ⟨hW,hE⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hW,mem_sdiff.mpr ⟨hP (mem_sdiff.mp hE).1,(mem_sdiff.mp hE).2⟩⟩

end OverfullWork.ChenShan
