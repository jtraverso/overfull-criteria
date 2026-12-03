module

public import OverfullWork.ChenShanBoundarySurplus

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- The parity of the number of vertices of a shore covered by a
matching is the parity of its crossing copies. Interior copies
contribute two covered vertices. -/
theorem boundary_color_shore_parity (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V)
    (hMatch : ∀ v, (quotientIncidences (ends G) F v).card ≤ 1) :
    (S ∩ boundaryColorVertices G F).card % 2 = (crossingCopies (ends G) F S).card % 2 := by
  let hit (e : Copies G) := ({(ends G e).1,(ends G e).2} : Finset V).filter (fun v => v ∈ S)
  have hEq : S ∩ boundaryColorVertices G F = F.biUnion hit := by
    ext v
    rw [mem_inter,mem_boundaryColorVertices,mem_biUnion]
    constructor
    · rintro ⟨hv,e,he⟩
      obtain ⟨heF,hi⟩ := mem_filter.mp he
      refine ⟨e,heF,mem_filter.mpr ⟨?_,hv⟩⟩
      simpa [Incident,eq_comm (a := v)] using hi
    · rintro ⟨e,heF,hv⟩
      obtain ⟨hp,hv⟩ := mem_filter.mp hv
      exact ⟨hv,e,mem_filter.mpr ⟨heF,by simpa [Incident,eq_comm (a := v)] using hp⟩⟩
  have hDis : (F : Set (Copies G)).PairwiseDisjoint hit := by
    intro e he e' he' hne
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    have hi : Incident (ends G) e v := by
      simpa [Incident,eq_comm (a := v)] using (mem_filter.mp hv).1
    have hi' : Incident (ends G) e' v := by
      simpa [Incident,eq_comm (a := v)] using (mem_filter.mp hv').1
    exact hne (card_le_one.mp (hMatch v) e (mem_filter.mpr ⟨he,hi⟩) e' (mem_filter.mpr ⟨he',hi'⟩))
  have hCount (e : Copies G) : (hit e).card =
      (if CopyCrosses S (ends G e) then 1 else 0) +
        2 * (if (ends G e).1 ∈ S ∧ (ends G e).2 ∈ S then 1 else 0) := by
    have hn := MultiGraph.GeneralCopies.loopless G e
    change (({(ends G e).1,(ends G e).2} : Finset V).filter (fun v => v ∈ S)).card = _
    by_cases h1 : (ends G e).1 ∈ S <;> by_cases h2 : (ends G e).2 ∈ S <;>
      simp [filter_insert,filter_singleton,h1,h2,hn,CopyCrosses]
  rw [hEq,card_biUnion hDis,sum_congr rfl (fun e _ => hCount e),sum_add_distrib,← mul_sum,Nat.add_mod]
  rw [Nat.mul_mod_right,add_zero,Nat.mod_mod]
  unfold crossingCopies
  rw [card_filter]

/-- Exceptional vertices are already covered, so the vertices left
uncovered in an ordinary core are exactly those left uncovered in
its enlarged part. Their number is even by the quotient parity. -/
theorem boundary_second_core_uncovered_even {Q : Type*} (P : QuotientParts V Q)
    (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V) (q : Q)
    (hCore : S ⊆ P.shore {q})
    (hAdded : ∀ v ∈ P.shore {q}, v ∉ S → v ∈ boundaryColorVertices G F)
    (hMatch : ∀ v, (quotientIncidences (ends G) F v).card ≤ 1)
    (hParity : (crossingCopies (ends G) F (P.shore {q})).card % 2 = (P.shore {q}).card % 2) :
    Even (S \ boundaryColorVertices G F).card := by
  let T := P.shore {q}
  let occupied := boundaryColorVertices G F
  have hEq : S \ occupied = T \ occupied := by
    ext v
    simp only [mem_sdiff]
    exact ⟨fun ⟨hs,hn⟩ => ⟨hCore hs,hn⟩,
      fun ⟨ht,hn⟩ => ⟨not_not.mp (fun hs => hn (hAdded v ht hs)),hn⟩⟩
  have hP : (T ∩ occupied).card % 2 = T.card % 2 :=
    (boundary_color_shore_parity G F T hMatch).trans hParity
  have hCard := card_sdiff_add_card_inter T occupied
  rw [hEq,Nat.even_iff]
  omega

/-- Cuts of individual quotient parts count the original crossing
copies at their labels. Interior copies are excluded from the
quotient even if they already carry a selected color. -/
theorem boundary_crossing_copies_of_quotient_shore {Q : Type*} (P : QuotientParts V Q)
    (G : MultiGraph V) (F : Finset (Copies G)) (q : Q) :
    crossingCopies (ends G) F (P.shore {q}) =
      quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (F ∩ P.real G) q := by
  ext e
  have hMem (v : V) : v ∈ P.shore {q} ↔ P.part v = q := by simp [QuotientParts.shore]
  have hCut : CopyCrosses (P.shore {q}) (ends G e) ↔
      P.part (ends G e).1 ≠ P.part (ends G e).2 ∧
      Incident (fun e => (P.part (ends G e).1,P.part (ends G e).2)) e q := by
    simp only [CopyCrosses,hMem,Incident]
    grind
  constructor
  · intro he
    obtain ⟨heF,heQ⟩ := mem_filter.mp he
    obtain ⟨heR,heQ⟩ := hCut.mp heQ
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨heF,(P.mem_real_iff G e).mpr heR⟩,heQ⟩
  · intro he
    obtain ⟨heF,heQ⟩ := mem_filter.mp he
    obtain ⟨heF,heR⟩ := mem_inter.mp heF
    exact mem_filter.mpr ⟨heF,hCut.mpr ⟨(P.mem_real_iff G e).mp heR,heQ⟩⟩

/-- The uncovered sets in an old ordinary core have the parity and
per-vertex load required by the adaptive completion lemma. -/
theorem boundary_second_core_parity_and_load {Q C : Type*} (P : QuotientParts V Q)
    (G : MultiGraph V) (selected : Finset C) (F : C → Finset (Copies G))
    (S : Finset V) (q : Q) (a : ℕ)
    (hCore : S ⊆ P.shore {q})
    (hAdded : ∀ c ∈ selected, ∀ v ∈ P.shore {q}, v ∉ S → v ∈ boundaryColorVertices G (F c))
    (hMatch : ∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (F c) v).card ≤ 1)
    (hParity : ∀ c ∈ selected, (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (F c ∩ P.real G) q).card % 2 =
        (P.shore {q}).card % 2)
    (hOut : ∀ c ∈ selected, ∀ e ∈ F c, ¬ ((ends G e).1 ∈ S ∧ (ends G e).2 ∈ S))
    (hDis : ∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (F c) (F d))
    (hExterior : ∀ v ∈ S, crossingIncidence G S v ≤ a) :
    (∀ c ∈ selected, Even (S \ boundaryColorVertices G (F c)).card) ∧
    (∀ v ∈ S, (selected.filter (fun c => v ∈ boundaryColorVertices G (F c))).card ≤ a) := by
  refine ⟨?_,fun v hv => (boundary_matching_exterior_load G S selected F v hv hOut hDis).trans
    (hExterior v hv)⟩
  intro c hc
  apply boundary_second_core_uncovered_even P G (F c) S q hCore (hAdded c hc) (hMatch c hc)
  rw [boundary_crossing_copies_of_quotient_shore]
  exact hParity c hc

/-- With linearly many reserve colors, the per-color endpoint
increase from surplus classes is linear in the old core error. -/
theorem boundary_surplus_endpoint_increase_le (γ κ : ℝ) (n h r a m : ℕ)
    (hγ : 0 < γ) (hκ : 0 < κ) (hn : 0 < n)
    (hDegree : γ * (n : ℝ) ≤ h) (hReserve : κ * (h : ℝ) ≤ r)
    (hCount : 2 * m ≤ n * a) :
    ((4 * (2 * (m / r + 1)) : ℕ) : ℝ) ≤ 4 * (a : ℝ) / (κ * γ) + 8 := by
  have hp : 0 < κ * γ := mul_pos hκ hγ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hR : κ * γ * (n : ℝ) ≤ r := by
    calc
      _ = κ * (γ * n) := by ring
      _ ≤ κ * h := mul_le_mul_of_nonneg_left hDegree hκ.le
      _ ≤ _ := hReserve
  have hDiv : ((m / r : ℕ) : ℝ) * r ≤ m := by exact_mod_cast Nat.div_mul_le_self m r
  have hCount' : (2 : ℝ) * m ≤ (n : ℝ) * a := by exact_mod_cast hCount
  have hFloor : (2 : ℝ) * (κ * γ) * ((m / r : ℕ) : ℝ) ≤ a := by
    apply le_of_mul_le_mul_right ?_ hn'
    have h := mul_le_mul_of_nonneg_left hR (show (0 : ℝ) ≤ (m / r : ℕ) by positivity)
    nlinarith only [h,hDiv,hCount']
  have hTerm : 8 * ((m / r : ℕ) : ℝ) ≤ 4 * (a : ℝ) / (κ * γ) :=
    (le_div_iff₀ hp).mpr (by nlinarith only [hFloor])
  push_cast
  linarith

end OverfullWork.ChenShan
