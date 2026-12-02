module

public import OverfullWork.ChenShanQuotientSeparators

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

/-- Index each bundle of the square by its clockwise first endpoint. -/
noncomputable def cycleFourBundle (ends : E → Fin 4 × Fin 4) (F : Finset E) (i : Fin 4) : Finset E :=
  parallelBundle ends F i (i + 1)

/-- All copies belong to one of the edges of the square. -/
def IsCycleFourSupport (ends : E → Fin 4 × Fin 4) (F : Finset E) : Prop :=
  ∀ e ∈ F, ∃ i : Fin 4, ends e = (i,i + 1) ∨ ends e = (i + 1,i)

private theorem cycleFour_edge_index_eq (i j : Fin 4)
    (h : (i = j ∧ i + 1 = j + 1) ∨ (i = j + 1 ∧ i + 1 = j)) : i = j := by
  rcases h with h | h
  · exact h.1
  · have hBad : ∀ j : Fin 4, (j + 1) + 1 ≠ j := by decide
    exact (hBad j (by rw [← h.1,h.2])).elim

theorem cycleFourBundle_index (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (e : E) (he : e ∈ F) :
    ∃! i, e ∈ cycleFourBundle ends F i := by
  obtain ⟨i,hi⟩ := hSupport e he
  refine ⟨i,(mem_parallelBundle ends F i (i+1) e).mpr ⟨he,hi⟩,?_⟩
  intro j hj
  have hj' := ((mem_parallelBundle ends F j (j+1) e).mp hj).2
  apply cycleFour_edge_index_eq
  rcases hi with h | h <;> rw [h] at hj' <;>
    simpa [Prod.ext_iff,eq_comm,or_comm,and_comm] using hj'

/-- The crossing copies are precisely the bundles whose endpoint pairs
cross the cut. -/
theorem crossingCopies_cycleFour_eq_biUnion (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (X : Finset (Fin 4)) :
    crossingCopies ends F X =
      (univ.filter (fun i : Fin 4 => CopyCrosses X (i,i + 1))).biUnion (cycleFourBundle ends F) := by
  ext e
  rw [crossingCopies,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨he,hc⟩
    obtain ⟨i,h⟩ := hSupport e he
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,(mem_parallelBundle ends F i (i+1) e).mpr ⟨he,h⟩⟩
    rcases h with h | h <;> simpa [h,CopyCrosses,or_comm] using hc
  · rintro ⟨i,hi,he⟩
    obtain ⟨hef,h⟩ := (mem_parallelBundle ends F i (i+1) e).mp he
    refine ⟨hef,?_⟩
    have hc := (mem_filter.mp hi).2
    rcases h with h | h <;> simpa [h,CopyCrosses,or_comm] using hc

private theorem cycleFour_indices_singleton (i : Fin 4) :
    (univ.filter (fun j : Fin 4 => CopyCrosses {i} (j,j+1))) = {i-1,i} := by
  ext j
  rw [mem_filter]
  simp only [mem_univ,true_and,mem_insert,mem_singleton,CopyCrosses]
  decide +revert

private theorem cycleFour_indices_adjacent_pair (i : Fin 4) :
    (univ.filter (fun j : Fin 4 => CopyCrosses {i,i+1} (j,j+1))) = {i-1,i+1} := by
  ext j
  rw [mem_filter]
  simp only [mem_univ,true_and,mem_insert,mem_singleton,CopyCrosses]
  decide +revert

private theorem cycleFour_indices_opposite_pair (i : Fin 4) :
    (univ.filter (fun j : Fin 4 => CopyCrosses {i,i+2} (j,j+1))) = univ := by
  ext j
  rw [mem_filter]
  simp only [mem_univ,true_and,mem_insert,mem_singleton,CopyCrosses]
  decide +revert

/-- A singleton cuts the two consecutive bundles at its vertex. -/
theorem crossingCopies_cycleFour_singleton (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (i : Fin 4) :
    crossingCopies ends F {i} = cycleFourBundle ends F (i-1) ∪ cycleFourBundle ends F i := by
  rw [crossingCopies_cycleFour_eq_biUnion ends F hSupport,cycleFour_indices_singleton]
  simp

/-- Two consecutive vertices cut a pair of opposite bundles. -/
theorem crossingCopies_cycleFour_adjacent_pair (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (i : Fin 4) :
    crossingCopies ends F {i,i+1} =
      cycleFourBundle ends F (i-1) ∪ cycleFourBundle ends F (i+1) := by
  rw [crossingCopies_cycleFour_eq_biUnion ends F hSupport,cycleFour_indices_adjacent_pair]
  simp

/-- A shore of two opposite vertices cuts every edge copy. -/
theorem crossingCopies_cycleFour_opposite_pair (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (i : Fin 4) :
    crossingCopies ends F {i,i+2} = F := by
  rw [crossingCopies_cycleFour_eq_biUnion ends F hSupport,cycleFour_indices_opposite_pair]
  ext e
  rw [mem_biUnion]
  constructor
  · rintro ⟨j,_,hj⟩
    exact ((mem_parallelBundle ends F j (j+1) e).mp hj).1
  · intro he
    obtain ⟨j,hj,_⟩ := cycleFourBundle_index ends F hSupport e he
    exact ⟨j,mem_univ _,hj⟩

theorem cycleFourBundle_disjoint (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (i j : Fin 4) (hNe : i ≠ j) :
    Disjoint (cycleFourBundle ends F i) (cycleFourBundle ends F j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  have he := ((mem_parallelBundle ends F i (i+1) e).mp hi).1
  obtain ⟨k,_,hk⟩ := cycleFourBundle_index ends F hSupport e he
  exact hNe ((hk i hi).trans (hk j hj).symm)

/-- Sum the sizes of the bundles crossed by a shore. -/
theorem crossingCopies_cycleFour_card (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (X : Finset (Fin 4)) :
    (crossingCopies ends F X).card =
      ∑ i ∈ univ.filter (fun i : Fin 4 => CopyCrosses X (i,i+1)), (cycleFourBundle ends F i).card := by
  rw [crossingCopies_cycleFour_eq_biUnion ends F hSupport,card_biUnion]
  intro i _ j _ hij
  exact cycleFourBundle_disjoint ends F hSupport i j hij

/-- Neighboring bundle sizes have the same parity in an even square. -/
theorem cycleFourBundle_adjacent_parity (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F)
    (hEven : ∀ i, Even (quotientIncidences ends F i).card) (i : Fin 4) :
    (cycleFourBundle ends F (i-1)).card % 2 = (cycleFourBundle ends F i).card % 2 := by
  have hNe : ∀ i : Fin 4, i - 1 ≠ i := by decide
  have hNext : ∀ i : Fin 4, i ≠ i+1 := by decide
  have hLoop (e : E) (he : e ∈ F) : (ends e).1 ≠ (ends e).2 := by
    obtain ⟨j,h | h⟩ := hSupport e he
    · simpa only [h] using hNext j
    · simpa only [h] using (hNext j).symm
  have ht := hEven i
  rw [← crossingCopies_singleton_eq_incident ends F i hLoop,
    crossingCopies_cycleFour_singleton ends F hSupport i,
    card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport _ _ (hNe i)),
    Nat.even_iff] at ht
  omega

/-- On any cut, count a class by summing its fibers over the selected
bundles incident with its vertex. -/
theorem classCutCopies_cycleFour_card (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (F : Finset E) (hSupport : IsCycleFourSupport ends F) (X : Finset (Fin 4))
    (q : Fin 4) (l : L) :
    (classCutCopies ends label F X q l).card =
      ∑ i ∈ univ.filter (fun i : Fin 4 => CopyCrosses X (i,i + 1) ∧ (i = q ∨ i+1 = q)),
        ((cycleFourBundle ends F i).filter (fun e => label q e = l)).card := by
  let I := univ.filter (fun i : Fin 4 => CopyCrosses X (i,i+1) ∧ (i = q ∨ i+1 = q))
  let B (i : Fin 4) := (cycleFourBundle ends F i).filter (fun e => label q e = l)
  have hEq : classCutCopies ends label F X q l = I.biUnion B := by
    ext e
    unfold classCutCopies quotientIncidences
    rw [mem_filter,mem_filter,crossingCopies_cycleFour_eq_biUnion ends F hSupport,
      mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨⟨⟨i,hi,he⟩,hq⟩,hl⟩
      have hc := (mem_filter.mp hi).2
      have hv := (bundle_incident ends F i (i+1) e he q).mp hq
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hc,hv⟩,mem_filter.mpr ⟨he,hl⟩⟩
    · rintro ⟨i,hi,he⟩
      obtain ⟨hx,hq⟩ := (mem_filter.mp hi).2
      obtain ⟨he,hl⟩ := mem_filter.mp he
      exact ⟨⟨⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,he⟩,
        (bundle_incident ends F i (i+1) e he q).mpr hq⟩,hl⟩
  rw [hEq,card_biUnion]
  intro i _ j _ hij
  exact (cycleFourBundle_disjoint ends F hSupport i j hij).mono (filter_subset _ _) (filter_subset _ _)

/-- A singleton shore counts a label in each of its two crossing bundles
that is incident with the vertex of the class. -/
theorem classCutCopies_cycleFour_singleton_card
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (q v : Fin 4) (l : L) :
    (classCutCopies ends label F {q} v l).card =
      (if v = q-1 ∨ v = q then
        ((cycleFourBundle ends F (q-1)).filter (fun e => label v e = l)).card else 0) +
      (if v = q ∨ v = q+1 then
        ((cycleFourBundle ends F q).filter (fun e => label v e = l)).card else 0) := by
  have hPrev : ∀ q : Fin 4, q-1 ≠ q := by decide
  have hMinus : ∀ q : Fin 4, q-1+1 = q := by decide
  rw [classCutCopies_cycleFour_card ends label F hSupport, ← filter_filter,
    cycleFour_indices_singleton, sum_filter, sum_pair (hPrev q), hMinus]
  simp only [eq_comm]

/-- At its own singleton cut a vertex sees both of its incident bundles. -/
theorem classCutCopies_cycleFour_own_singleton_card
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (q : Fin 4) (l : L) :
    (classCutCopies ends label F {q} q l).card =
      ((cycleFourBundle ends F (q-1)).filter (fun e => label q e = l)).card +
      ((cycleFourBundle ends F q).filter (fun e => label q e = l)).card := by
  rw [classCutCopies_cycleFour_card ends label F hSupport]
  have hi : univ.filter (fun i : Fin 4 => CopyCrosses {q} (i,i+1) ∧ (i = q ∨ i+1 = q)) =
      {q-1,q} := by
    ext j
    rw [mem_filter]
    simp only [mem_univ,true_and,mem_insert,mem_singleton,CopyCrosses]
    decide +revert
  rw [hi,sum_pair (show q - 1 ≠ q from (by decide : ∀ v : Fin 4, v-1 ≠ v) q)]

/-- At another vertex a singleton cut sees at most one incident
bundle. With uniform sizes and more than one label per endpoint,
its incidence class inequalities are therefore strict. -/
theorem cycleFour_remote_singleton_classes_strict
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F)
    (m : ℕ) (hm : 0 < m) (hUniform : ∀ j, (cycleFourBundle ends F j).card = m)
    (hVar : ∀ i q, q = i ∨ q = i+1 →
      ∃ e ∈ cycleFourBundle ends F i, ∃ f ∈ cycleFourBundle ends F i, label q e ≠ label q f)
    (q v : Fin 4) (hqv : q ≠ v) (l : L) :
    2 * (classCutCopies ends label F {q} v l).card < (crossingCopies ends F {q}).card := by
  let I := univ.filter (fun i : Fin 4 => CopyCrosses {q} (i,i+1) ∧ (i = v ∨ i+1 = v))
  have hNotTwo : ∀ q v i j : Fin 4, q ≠ v →
      (i = q ∨ i+1 = q) → (i = v ∨ i+1 = v) →
      (j = q ∨ j+1 = q) → (j = v ∨ j+1 = v) → i = j := by decide
  have hI : I.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have h := (mem_filter.mp hi).2
    have h' := (mem_filter.mp hj).2
    have hx : i = q ∨ i+1 = q := by simpa only [mem_singleton] using h.1.imp And.left And.left
    have hy : j = q ∨ j+1 = q := by simpa only [mem_singleton] using h'.1.imp And.left And.left
    exact hNotTwo q v i j hqv hx h.2 hy h'.2
  have hFib (i : Fin 4) (hi : i ∈ I) :
      ((cycleFourBundle ends F i).filter (fun e => label v e = l)).card ≤ m-1 := by
    have hp := (mem_filter.mp hi).2.2
    have hs : ((cycleFourBundle ends F i).filter (fun e => label v e = l)).card <
        (cycleFourBundle ends F i).card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
      intro h
      obtain ⟨e,he,f,hf,hn⟩ := hVar i v (hp.imp Eq.symm Eq.symm)
      have he' : e ∈ (cycleFourBundle ends F i).filter (fun e => label v e = l) := h.symm ▸ he
      have hf' : f ∈ (cycleFourBundle ends F i).filter (fun e => label v e = l) := h.symm ▸ hf
      exact hn ((mem_filter.mp he').2.trans (mem_filter.mp hf').2.symm)
    rw [hUniform] at hs
    omega
  rw [classCutCopies_cycleFour_card ends label F hSupport,
    crossingCopies_cycleFour_singleton ends F hSupport]
  have hNe : ∀ i : Fin 4, i-1 ≠ i := by decide
  rw [card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport _ _ (hNe q)),
    hUniform,hUniform]
  change 2 * (∑ i ∈ I, ((cycleFourBundle ends F i).filter (fun e => label v e = l)).card) < m+m
  have hs := sum_le_sum hFib
  simp only [sum_const,Nat.nsmul_eq_mul] at hs
  have ht : I.card * (m-1) ≤ m-1 := by simpa using Nat.mul_le_mul_right (m-1) hI
  omega

/-- In a cut at two consecutive vertices, each incidence class is
contained in exactly the crossing bundle at its vertex. -/
theorem classCutCopies_cycleFour_adjacent_pair
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (i v : Fin 4) (l : L) :
    classCutCopies ends label F {i,i+1} v l =
      (cycleFourBundle ends F (if v = i-1 ∨ v = i then i-1 else i+1)).filter
        (fun e => label v e = l) := by
  have hOpp : ∀ i v : Fin 4, (v = i + 1 ∨ v = (i + 1) + 1) ↔ ¬ (v = i - 1 ∨ v = i) := by decide
  have hMinus : ∀ i : Fin 4, i - 1 + 1 = i := by decide
  have hE (e : E) (he : e ∈ cycleFourBundle ends F (i-1)) :
      Incident ends e v ↔ v = i-1 ∨ v = i := by
    rw [bundle_incident ends F (i-1) (i-1+1) e he,hMinus]
    tauto
  have hF (e : E) (he : e ∈ cycleFourBundle ends F (i+1)) :
      Incident ends e v ↔ ¬ (v = i-1 ∨ v = i) := by
    rw [bundle_incident ends F (i+1) (i+1+1) e he,← hOpp i v]
    tauto
  ext e
  unfold classCutCopies quotientIncidences
  rw [mem_filter,mem_filter,crossingCopies_cycleFour_adjacent_pair ends F hSupport,mem_union,
    mem_filter]
  by_cases hv : v = i-1 ∨ v = i
  · simp only [hv,ite_true]
    constructor
    · rintro ⟨⟨he | he,hi⟩,hl⟩
      · exact ⟨he,hl⟩
      · exact ((hF e he).mp hi hv).elim
    · exact fun ⟨he,hl⟩ => ⟨⟨Or.inl he,(hE e he).mpr hv⟩,hl⟩
  · simp only [hv,ite_false]
    constructor
    · rintro ⟨⟨he | he,hi⟩,hl⟩
      · exact (hv ((hE e he).mp hi)).elim
      · exact ⟨he,hl⟩
    · exact fun ⟨he,hl⟩ => ⟨⟨Or.inr he,(hF e he).mpr hv⟩,hl⟩

/-- Opposite shores count the full incidence class at every vertex,
just as the singleton shore at that vertex does. -/
theorem classCutCopies_cycleFour_opposite_pair_eq_own
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (i v : Fin 4) (l : L) :
    classCutCopies ends label F {i,i+2} v l = classCutCopies ends label F {v} v l := by
  have hNext : ∀ v : Fin 4, v ≠ v+1 := by decide
  have hLoop (e : E) (he : e ∈ F) : (ends e).1 ≠ (ends e).2 := by
    obtain ⟨j,h | h⟩ := hSupport e he
    · simpa only [h] using hNext j
    · simpa only [h] using (hNext j).symm
  unfold classCutCopies
  rw [crossingCopies_cycleFour_opposite_pair ends F hSupport,
    crossingCopies_singleton_eq_incident ends F v hLoop]
  have hi : quotientIncidences ends (quotientIncidences ends F v) v = quotientIncidences ends F v :=
    filter_eq_self.mpr (fun _ he => (mem_filter.mp he).2)
  rw [hi]

/-- The singleton shores and the shores of two consecutive vertices
suffice for cut admissibility on a square of any bundle sizes. -/
theorem cycleFour_cutAdmissible_iff_local
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) :
    CutAdmissible ends label F ↔
      (∀ q v l, 2 * (classCutCopies ends label F {q} v l).card ≤
        (crossingCopies ends F {q}).card) ∧
      (∀ q v l, 2 * (classCutCopies ends label F {q,q+1} v l).card ≤
        (crossingCopies ends F {q,q+1}).card) := by
  refine ⟨fun h => ⟨fun q => h {q}, fun q => h {q,q+1}⟩, ?_⟩
  rintro ⟨hSingle,hPair⟩
  apply (cutAdmissible_iff_small_shores ends label F (by simp)).mpr
  intro X hX v l
  rcases X.eq_empty_or_nonempty with rfl | hN
  · simp [classCutCopies,quotientIncidences,crossingCopies,CopyCrosses]
  by_cases hOne : X.card = 1
  · obtain ⟨q,rfl⟩ := card_eq_one.mp hOne
    exact hSingle q v l
  have hTwo : X.card = 2 := by have := card_pos.mpr hN; omega
  obtain ⟨q,r,hqr,rfl⟩ := card_eq_two.mp hTwo
  have hPairs : ∀ i j : Fin 4, i ≠ j → j = i+1 ∨ i = j+1 ∨ j = i+2 := by decide
  rcases hPairs q r hqr with h | h | h
  · rw [h]
    exact hPair q v l
  · rw [pair_comm,h]
    exact hPair r v l
  · rw [h,classCutCopies_cycleFour_opposite_pair_eq_own ends label F hSupport,
      crossingCopies_cycleFour_opposite_pair ends F hSupport]
    exact (hSingle v v l).trans (card_le_card (filter_subset _ _))

/-- In a cut at opposite vertices, admissibility on each singleton
bounds its classes by half the degree at that vertex. -/
theorem classCutCopies_cycleFour_opposite_pair_bound
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (i v : Fin 4) (l : L) :
    2 * (classCutCopies ends label F {i,i+2} v l).card ≤
      (cycleFourBundle ends F (v-1)).card + (cycleFourBundle ends F v).card := by
  have hNe : ∀ v : Fin 4, v - 1 ≠ v := by decide
  rw [classCutCopies_cycleFour_opposite_pair_eq_own ends label F hSupport,
    ← card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport _ _ (hNe v)),
    ← crossingCopies_cycleFour_singleton ends F hSupport]
  exact hAdm {v} v l

/-- If two single-bundle class constraints are tight against positive
partners, their fibers in that bundle intersect. In particular, one
copy can meet both of those constraints. -/
theorem exists_copy_in_two_tight_cycleFour_fibers
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (i v w : Fin 4) (l m : L) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hTightV : 2 * ((cycleFourBundle ends F i).filter (fun e => label v e = l)).card =
      (cycleFourBundle ends F i).card + a)
    (hTightW : 2 * ((cycleFourBundle ends F i).filter (fun e => label w e = m)).card =
      (cycleFourBundle ends F i).card + b) :
    ∃ e ∈ cycleFourBundle ends F i, label v e = l ∧ label w e = m := by
  let B := cycleFourBundle ends F i
  let A := B.filter (fun e => label v e = l)
  let C := B.filter (fun e => label w e = m)
  have hBound : (A ∪ C).card ≤ B.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hSum := card_union_add_card_inter A C
  change 2 * A.card = B.card + a at hTightV
  change 2 * C.card = B.card + b at hTightW
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (A ∩ C).card by omega)
  obtain ⟨hev,hew⟩ := mem_inter.mp he
  exact ⟨e,(mem_filter.mp hev).1,(mem_filter.mp hev).2,(mem_filter.mp hew).2⟩

/-- When the four bundles have the same positive size and each
endpoint sees more than one label in its bundle, all cuts with
two vertices on each shore have strict class inequalities. -/
theorem cycleFour_two_against_two_classes_strict
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (m : ℕ) (hm : 0 < m) (hUniform : ∀ j, (cycleFourBundle ends F j).card = m)
    (hVar : ∀ i q, q = i ∨ q = i+1 →
      ∃ e ∈ cycleFourBundle ends F i, ∃ f ∈ cycleFourBundle ends F i, label q e ≠ label q f)
    (X : Finset (Fin 4)) (hX : X.card = 2) (v : Fin 4) (l : L) :
    2 * (classCutCopies ends label F X v l).card < (crossingCopies ends F X).card := by
  have hPairs : ∀ u w : Fin 4, u ≠ w → w = u+1 ∨ u = w+1 ∨ w = u+2 := by decide
  obtain ⟨u,w,huw,rfl⟩ := card_eq_two.mp hX
  have hAdjacent (i : Fin 4) :
      2 * (classCutCopies ends label F {i,i+1} v l).card <
        (crossingCopies ends F {i,i+1}).card := by
    rw [classCutCopies_cycleFour_adjacent_pair ends label F hSupport,
      crossingCopies_cycleFour_adjacent_pair ends F hSupport]
    have hNe : ∀ i : Fin 4, i-1 ≠ i+1 := by decide
    rw [card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport _ _ (hNe i)),hUniform,hUniform]
    let j := if v = i-1 ∨ v = i then i-1 else i+1
    have hHit : v = j ∨ v = j+1 := by
      have hMinus : ∀ i : Fin 4, i-1+1 = i := by decide
      have hSplit : ∀ i v : Fin 4, ¬ (v = i-1 ∨ v = i) → v = i+1 ∨ v = (i+1)+1 := by decide
      by_cases h : v = i-1 ∨ v = i
      · simp [j,h,hMinus]
      · simpa [j,h] using hSplit i v h
    change 2 * ((cycleFourBundle ends F j).filter (fun e => label v e = l)).card < m+m
    have hLess : ((cycleFourBundle ends F j).filter (fun e => label v e = l)).card <
        (cycleFourBundle ends F j).card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
      intro hAll
      obtain ⟨e,he,f,hf,hne⟩ := hVar j v hHit
      have he' : e ∈ (cycleFourBundle ends F j).filter (fun e => label v e = l) := hAll.symm ▸ he
      have hf' : f ∈ (cycleFourBundle ends F j).filter (fun e => label v e = l) := hAll.symm ▸ hf
      exact hne ((mem_filter.mp he').2.trans (mem_filter.mp hf').2.symm)
    rw [hUniform] at hLess
    omega
  rcases (hPairs u w huw) with h | h | h
  · rw [h]
    exact hAdjacent u
  · rw [pair_comm,h]
    exact hAdjacent w
  · rw [h]
    have hs := classCutCopies_cycleFour_opposite_pair_bound ends label F hSupport hAdm u v l
    simp only [hUniform] at hs
    have hTotal := crossingCopies_cycleFour_card ends F hSupport {u,u+2}
    rw [cycleFour_indices_opposite_pair] at hTotal
    simp [hUniform] at hTotal
    omega

/-- For uniform bundles, the only inequalities needed for cut
admissibility are the bounds on the full classes at their own vertices.
Every nonempty cut crosses at least two bundles. -/
theorem cycleFour_uniform_admissible_iff_own
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F)
    (m : ℕ) (hUniform : ∀ j, (cycleFourBundle ends F j).card = m) :
    CutAdmissible ends label F ↔
      ∀ q l, ((cycleFourBundle ends F (q-1)).filter (fun e => label q e = l)).card +
        ((cycleFourBundle ends F q).filter (fun e => label q e = l)).card ≤ m := by
  have hPrev : ∀ q : Fin 4, q-1 ≠ q := by decide
  have hOpp : ∀ q : Fin 4, q-1 ≠ q+1 := by decide
  have hNext : ∀ q : Fin 4, q ≠ q+1 := by decide
  have hLoop (e : E) (he : e ∈ F) : (ends e).1 ≠ (ends e).2 := by
    obtain ⟨j,h | h⟩ := hSupport e he
    · simpa only [h] using hNext j
    · simpa only [h] using (hNext j).symm
  have hSingleton (q : Fin 4) : (crossingCopies ends F {q}).card = m+m := by
    rw [crossingCopies_cycleFour_singleton ends F hSupport,
      card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport _ _ (hPrev q)),hUniform,hUniform]
  constructor
  · intro h q l
    have hl := h {q} q l
    rw [classCutCopies_cycleFour_own_singleton_card ends label F hSupport,hSingleton] at hl
    omega
  · intro h
    apply (cutAdmissible_iff_small_shores ends label F (by simp)).mpr
    intro X hX q l
    have hSub : classCutCopies ends label F X q l ⊆ classCutCopies ends label F {q} q l := by
      intro e he
      unfold classCutCopies quotientIncidences at he ⊢
      obtain ⟨hi,hl⟩ := mem_filter.mp he
      obtain ⟨hc,hv⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hv⟩,hl⟩
      rw [crossingCopies_singleton_eq_incident ends F q hLoop]
      exact mem_filter.mpr ⟨(mem_filter.mp hc).1,hv⟩
    have hOwn := h q l
    have hCard := card_le_card hSub
    rw [classCutCopies_cycleFour_own_singleton_card ends label F hSupport] at hCard
    have hLe := hCard.trans hOwn
    rcases X.eq_empty_or_nonempty with hE | hN
    · have he : crossingCopies ends F X = ∅ := by simp [hE,crossingCopies,CopyCrosses]
      unfold classCutCopies
      rw [he]
      simp [quotientIncidences]
    · by_cases hOne : X.card = 1
      · obtain ⟨v,rfl⟩ := card_eq_one.mp hOne
        rw [hSingleton]
        omega
      · have hPairs : ∀ u w : Fin 4, u ≠ w → w = u+1 ∨ u = w+1 ∨ w = u+2 := by decide
        have hTwo : X.card = 2 := by have hh := card_pos.mpr hN; omega
        obtain ⟨u,w,huw,rfl⟩ := card_eq_two.mp hTwo
        have hAdj (v : Fin 4) : (crossingCopies ends F {v,v+1}).card = m+m := by
          rw [crossingCopies_cycleFour_adjacent_pair ends F hSupport,
            card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport _ _ (hOpp v)),hUniform,hUniform]
        rcases hPairs u w huw with hh | hh | hh
        · rw [hh] at hLe ⊢
          rw [hAdj]
          omega
        · rw [pair_comm,hh] at hLe ⊢
          rw [hAdj]
          omega
        · rw [hh] at hLe ⊢
          have hs := crossingCopies_cycleFour_card ends F hSupport {u,u+2}
          rw [cycleFour_indices_opposite_pair] at hs
          simp [hUniform] at hs
          omega

private theorem cycleFour_bundle_cutAdmissible (ends : E → Fin 4 × Fin 4)
    (label : Fin 4 → E → L) (F : Finset E) (i : Fin 4)
    (hBalanced : ∀ q l, q = i ∨ q = i+1 →
      2 * ((cycleFourBundle ends F i).filter (fun e => label q e = l)).card ≤
        (cycleFourBundle ends F i).card) :
    CutAdmissible ends label (cycleFourBundle ends F i) := by
  intro X v l
  let B := cycleFourBundle ends F i
  have hCross (e : E) (he : e ∈ B) : CopyCrosses X (ends e) ↔ CopyCrosses X (i,i+1) := by
    rcases ((mem_parallelBundle ends F i (i+1) e).mp he).2 with h | h <;>
      simp [h,CopyCrosses,or_comm]
  by_cases h : CopyCrosses X (i,i+1)
  · have hAll : crossingCopies ends B X = B :=
      filter_eq_self.mpr (fun e he => (hCross e he).mpr h)
    unfold classCutCopies
    rw [hAll]
    by_cases hv : v = i ∨ v = i+1
    · have hI : quotientIncidences ends B v = B :=
        filter_eq_self.mpr (fun e he =>
          (bundle_incident ends F i (i+1) e he v).mpr (hv.imp Eq.symm Eq.symm))
      rw [hI]
      exact hBalanced v l hv
    · have hI : quotientIncidences ends B v = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro e he hInc
        exact hv (((bundle_incident ends F i (i+1) e he v).mp hInc).imp Eq.symm Eq.symm)
      rw [hI]
      simp
  · have hNone : crossingCopies ends B X = ∅ :=
      filter_eq_empty_iff.mpr (fun e he hc => h ((hCross e he).mp hc))
    unfold classCutCopies
    rw [hNone]
    simp [quotientIncidences]

/-- Individually even and admissible bundles give a compatible
decomposition of the square into digons. -/
theorem exists_compatible_decomposition_of_cycleFour_balanced_bundles [Fintype L]
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F)
    (hEven : ∀ i, Even (cycleFourBundle ends F i).card)
    (hBalanced : ∀ i q l, q = i ∨ q = i+1 →
      2 * ((cycleFourBundle ends F i).filter (fun e => label q e = l)).card ≤
        (cycleFourBundle ends F i).card) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  have hNext : ∀ i : Fin 4, i ≠ i+1 := by decide
  have hParts (i : Fin 4) :
      ∃ (k : ℕ) (C : Fin k → Finset E),
        (∀ j, C j ⊆ cycleFourBundle ends F i ∧ IsQuotientCircuit ends (C j) ∧
          RespectsIncidenceClasses ends label (C j)) ∧
        (∀ e ∈ cycleFourBundle ends F i, ∃! j, e ∈ C j) := by
    apply exists_compatible_decomposition_two_parts ends label _ i (i+1) (hNext i)
      (fun e he => ((mem_parallelBundle ends F i (i+1) e).mp he).2) _
      (cycleFour_bundle_cutAdmissible ends label F i (hBalanced i))
    have hI : quotientIncidences ends (cycleFourBundle ends F i) i = cycleFourBundle ends F i :=
      filter_eq_self.mpr (fun e he => (bundle_incident ends F i (i+1) e he i).mpr (Or.inl rfl))
    change Even (quotientIncidences ends (cycleFourBundle ends F i) i).card
    rw [hI]
    exact hEven i
  choose k C hC hCover using hParts
  let I := Σ i : Fin 4, Fin (k i)
  let D (i : I) := C i.1 i.2
  let reindex := Fintype.equivFin I
  refine ⟨Fintype.card I,D ∘ reindex.symm,?_,?_⟩
  · intro i
    let j := reindex.symm i
    have hj := hC j.1 j.2
    exact ⟨fun _ he => ((mem_parallelBundle ends F j.1 (j.1+1) _).mp (hj.1 he)).1,hj.2⟩
  · intro e he
    obtain ⟨i,hi,hUniqueI⟩ := cycleFourBundle_index ends F hSupport e he
    obtain ⟨j,hj,hUniqueJ⟩ := hCover i e hi
    let p : I := ⟨i,j⟩
    refine ⟨reindex p,?_,?_⟩
    · change e ∈ D (reindex.symm (reindex p))
      simpa only [Equiv.symm_apply_apply] using hj
    · intro l hl
      let q := reindex.symm l
      have hMem : e ∈ C q.1 q.2 := hl
      have hEq : q.1 = i := hUniqueI q.1 ((hC q.1 q.2).1 hMem)
      have hSame : q = p := by
        rcases q with ⟨r,t⟩
        change r = i at hEq
        subst i
        rw [hUniqueJ t hMem]
      exact reindex.symm.injective (hSame.trans (reindex.symm_apply_apply p).symm)

/-- Uniform positive bundles with varied labels contain a removable
digon in each chosen bundle. -/
theorem exists_removable_digon_of_uniform_cycleFour
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (m : ℕ) (hm : 0 < m) (hUniform : ∀ j, (cycleFourBundle ends F j).card = m)
    (hVar : ∀ i q, q = i ∨ q = i+1 →
      ∃ e ∈ cycleFourBundle ends F i, ∃ f ∈ cycleFourBundle ends F i, label q e ≠ label q f)
    (i : Fin 4) :
    ∃ D ⊆ cycleFourBundle ends F i, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  have hNext : ∀ j : Fin 4, j ≠ j+1 := by decide
  have hPrev : ∀ j : Fin 4, j-1 ≠ j := by decide
  have hPrevNext : ∀ j : Fin 4, j-1+1 = j := by decide
  have hNextPrev : ∀ j : Fin 4, j+1-1 = j := by decide
  have hLoop (e : E) (he : e ∈ F) : (ends e).1 ≠ (ends e).2 := by
    obtain ⟨j,h | h⟩ := hSupport e he
    · simpa only [h] using hNext j
    · simpa only [h] using (hNext j).symm
  have hCut (q : Fin 4) : (crossingCopies ends F {q}).card = m+m := by
    rw [crossingCopies_cycleFour_singleton ends F hSupport,
      card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport _ _ (hPrev q)),hUniform,hUniform]
  have hEven (q : Fin 4) : Even (quotientIncidences ends F q).card := by
    rw [← crossingCopies_singleton_eq_incident ends F q hLoop,hCut]
    exact ⟨m,rfl⟩
  obtain ⟨e,he,f,hf,hea,heb,hOwnA,hOwnB⟩ := exists_equal_arms_covering_digon
    (cycleFourBundle ends F i) (cycleFourBundle ends F (i-1)) (cycleFourBundle ends F (i+1))
    (label i) (label (i+1)) (by rw [hUniform,hUniform]) (by rw [hUniform,hUniform])
    (hVar i i (Or.inl rfl)) (hVar i (i+1) (Or.inr rfl))
    (hVar (i-1) i (Or.inr (hPrevNext i).symm)) (hVar (i+1) (i+1) (Or.inl rfl))
  have hC := parallel_pair_is_compatible_circuit ends label F i (i+1) e f (hNext i) he hf hea heb
  let D : Finset E := {e,f}
  have hSub : D ⊆ cycleFourBundle ends F i := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · exact h.symm ▸ he
    · exact (mem_singleton.mp h).symm ▸ hf
  have hSubF : D ⊆ F := fun x hx => ((mem_parallelBundle ends F i (i+1) x).mp (hSub hx)).1
  have hDtwo : D.card = 2 := card_pair (fun h => hea (congrArg (label i) h))
  refine ⟨D,hSub,hDtwo,hC.1,hC.2,?_⟩
  apply (cutAdmissible_sdiff_circuit_iff_of_order_le_four ends label F D (by simp)
    hLoop hSubF hC.1 hC.2 hEven hAdm).mpr
  intro X hX v l
  constructor
  · intro hNe hT
    by_cases hTwo : X.card = 2
    · exact ((cycleFour_two_against_two_classes_strict ends label F hSupport hAdm
        m hm hUniform hVar X hTwo v l).ne hT).elim
    have hXpos : 0 < X.card := by
      by_contra! hn
      have hEmpty := card_eq_zero.mp (by omega : X.card = 0)
      exact (not_nonempty_iff_eq_empty.mpr (by simp [hEmpty,crossingCopies,CopyCrosses])) hNe
    obtain ⟨q,rfl⟩ := card_eq_one.mp (by omega : X.card = 1)
    by_cases hqv : q = v
    swap
    · exact ((cycleFour_remote_singleton_classes_strict ends label F hSupport
        m hm hUniform hVar q v hqv l).ne hT).elim
    subst v
    have hq : q = i ∨ q = i + 1 := by
      obtain ⟨x,hx⟩ := hNe
      obtain ⟨hxD,hCross⟩ := mem_filter.mp hx
      have hInc : Incident ends x q := by
        simpa only [mem_singleton,Incident] using hCross.imp And.left And.left
      exact ((bundle_incident ends F i (i+1) x (hSub hxD) q).mp hInc).imp Eq.symm Eq.symm
    have hOwn : label q e = l ∨ label q f = l := by
      rw [classCutCopies_cycleFour_own_singleton_card ends label F hSupport,hCut] at hT
      rcases hq with h | h
      · subst q
        exact hOwnA l (by rw [hUniform]; omega)
      · subst q
        rw [hNextPrev] at hT
        exact hOwnB l (by rw [hUniform]; omega)
    have hCrossEq := crossingCopies_singleton_eq_incident ends D q (fun x hx => hLoop x (hSubF hx))
    have hTwo : (crossingCopies ends D {q}).card = 2 := by
      rw [hCrossEq] at hNe ⊢
      exact hC.1.2.1 q hNe
    refine ⟨hTwo,?_⟩
    rcases hOwn with heq | hfq
    · exact ⟨e,parallel_member_in_class_cut ends label F i (i+1) e he D (mem_insert_self _ _)
        (hNext i) q q hq (hq.imp Eq.symm Eq.symm) l heq⟩
    · exact ⟨f,parallel_member_in_class_cut ends label F i (i+1) f hf D
        (mem_insert_of_mem (mem_singleton_self _)) (hNext i) q q hq (hq.imp Eq.symm Eq.symm) l hfq⟩
  · intro hFour _
    have hLe := card_le_card (filter_subset (fun e => CopyCrosses X (ends e)) D)
    change (crossingCopies ends D X).card ≤ D.card at hLe
    omega

end OverfullWork.ChenShan
