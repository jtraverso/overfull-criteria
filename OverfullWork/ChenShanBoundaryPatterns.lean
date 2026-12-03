module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Data.Sym.Card
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

/-- Definition 5.17. The third field stores the parity of the
number of joining edges. In the one-core case the second core is
empty, so both Boolean fields are false on the extracted pattern. -/
structure BoundaryPattern (Z : Type*) where
  internalPairs : Finset {p : Sym2 Z // ¬ p.IsDiag}
  assignedSecond : Z → Bool
  joiningOdd : Bool

/-- A product encoding gives the upper bound in the paper. It
includes all realizable patterns, with unused bits fixed by extraction. -/
def BoundaryPattern.encoding (Z : Type*) :
    BoundaryPattern Z ≃
      Finset {p : Sym2 Z // ¬ p.IsDiag} × (Z → Bool) × Bool where
  toFun P := (P.internalPairs,P.assignedSecond,P.joiningOdd)
  invFun P := ⟨P.1,P.2.1,P.2.2⟩
  left_inv := by intro P; cases P; rfl
  right_inv := by rintro ⟨_,_,_⟩; rfl

noncomputable instance {Z : Type*} [Fintype Z] : Fintype (BoundaryPattern Z) :=
  Fintype.ofEquiv _ (BoundaryPattern.encoding Z).symm

/-- The bound denoted by `b₂(t)` in §5.2.2. -/
def boundaryPatternBound (t : ℕ) : ℕ := 2^(t.choose 2)*2^(t+1)

theorem boundaryPattern_card (Z : Type*) [Fintype Z] :
    Fintype.card (BoundaryPattern Z) = boundaryPatternBound (Fintype.card Z) := by
  rw [Fintype.card_congr (BoundaryPattern.encoding Z)]
  simp only [Fintype.card_prod,Fintype.card_finset,Sym2.card_subtype_not_diag,
    Fintype.card_fun,Fintype.card_bool,boundaryPatternBound,pow_succ]

variable {V : Type*} [Fintype V]

/-- Extract the internal pairs, second-core assignment and joining
parity directly from the matching support. Edge multiplicities or
labels outside the exceptional set do not enter the encoding. -/
noncomputable def boundaryPatternOfMatching (M : SimpleGraph V)
    (A B Z : Finset V) : BoundaryPattern ↥Z where
  internalPairs := univ.filter fun p => p.val ∈ (M.induce (Z : Set V)).edgeSet
  assignedSecond z := decide (∃ y ∈ B, M.Adj z.val y)
  joiningOdd := decide (Odd (M.between (A : Set V) (B : Set V)).edgeFinset.card)

theorem boundaryPattern_internalPair (M : SimpleGraph V) (A B Z : Finset V)
    (x y : ↥Z) (hxy : x ≠ y) :
    ⟨s(x,y), by simpa using hxy⟩ ∈ (boundaryPatternOfMatching M A B Z).internalPairs ↔
      M.Adj x.val y.val := by
  simp [boundaryPatternOfMatching,mem_edgeSet]

theorem boundaryPattern_assignedSecond (M : SimpleGraph V) (A B Z : Finset V) (x : ↥Z) :
    (boundaryPatternOfMatching M A B Z).assignedSecond x = true ↔
      ∃ y ∈ B, M.Adj x.val y := by
  simp [boundaryPatternOfMatching]

theorem boundaryPattern_joiningOdd (M : SimpleGraph V) (A B Z : Finset V) :
    (boundaryPatternOfMatching M A B Z).joiningOdd = true ↔
      Odd (M.between (A : Set V) (B : Set V)).edgeFinset.card := by
  simp [boundaryPatternOfMatching]

/-- If the matching covers each vertex once, the assignment bit
distinguishes the two possible cores for each exceptional vertex
whose partner is outside the exceptional set. -/
theorem boundaryPattern_assignedFirst (M : SimpleGraph V) (A B Z : Finset V)
    (hUnion : A ∪ B ∪ Z = univ) (hAB : Disjoint A B)
    (hMatch : ∀ x, ∃! y, M.Adj x y) (x : ↥Z)
    (hOutside : ∀ y ∈ Z, ¬ M.Adj x.val y) :
    (boundaryPatternOfMatching M A B Z).assignedSecond x = false ↔
      ∃ y ∈ A, M.Adj x.val y := by
  rw [← Bool.not_eq_true, boundaryPattern_assignedSecond]
  obtain ⟨y,hy,hUnique⟩ := hMatch x.val
  constructor
  · intro h
    have hy' : y ∈ A ∪ B ∪ Z := hUnion ▸ mem_univ y
    rcases mem_union.mp hy' with hAB' | hz
    · exact (mem_union.mp hAB').elim (fun ha => ⟨y,ha,hy⟩)
        (fun hb => (h ⟨y,hb,hy⟩).elim)
    · exact (hOutside y hz hy).elim
  · rintro ⟨y',hy',hEdge⟩ ⟨z,hz,hzEdge⟩
    have hEq := (hUnique y' hEdge).trans (hUnique z hzEdge).symm
    exact Finset.disjoint_left.mp hAB hy' (hEq.symm ▸ hz)

section Compression

/-- The total number of endpoints in a set, counted over edge supports. -/
noncomputable def boundaryIncidences (F : Finset (Sym2 V)) (A : Finset V) : ℕ :=
  ∑ e ∈ F, (A.filter fun v => v ∈ e).card

private theorem boundaryIncidences_eq_degree_sum (M : SimpleGraph V) (A : Finset V) :
    boundaryIncidences M.edgeFinset A = ∑ v ∈ A, M.degree v := by
  unfold boundaryIncidences
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← card_filter,← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree]

private theorem joining_edge_iff_odd_incidence (M : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) {e : Sym2 V} (he : e ∈ M.edgeFinset)
    (hInside : ∀ v ∈ e, v ∈ A ∪ B) :
    e ∈ (M.between (A : Set V) (B : Set V)).edgeFinset ↔
      Odd (A.filter fun v => v ∈ e).card := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    have hx := mem_union.mp (hInside x (by simp))
    have hy := mem_union.mp (hInside y (by simp))
    have hadj : M.Adj x y := by simpa only [mem_edgeFinset,mem_edgeSet] using he
    have hxy := hadj.ne
    simp only [mem_edgeFinset,mem_edgeSet,between_adj,mem_coe,hadj,true_and]
    have hFound : (A.filter fun v => v ∈ s(x,y)) =
        ({x,y} : Finset V).filter (fun v => v ∈ A) := by
      ext z
      simp [Sym2.mem_iff,and_comm]
    rw [hFound,filter_insert,filter_singleton]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · simp [hx,hy,hxy,show x ∉ B from fun h => Finset.disjoint_left.mp hAB hx h,
        show y ∉ B from fun h => Finset.disjoint_left.mp hAB hy h]
    · simp [hx,hy,show x ∉ B from fun h => Finset.disjoint_left.mp hAB hx h,
        show y ∉ A from fun h => Finset.disjoint_left.mp hAB h hy]
    · simp [hx,hy,show x ∉ A from fun h => Finset.disjoint_left.mp hAB h hx,
        show y ∉ B from fun h => Finset.disjoint_left.mp hAB hy h]
    · simp [hx,hy,show x ∉ A from fun h => Finset.disjoint_left.mp hAB h hx,
        show y ∉ A from fun h => Finset.disjoint_left.mp hAB h hy]

private theorem boundary_compression_first_core (M : SimpleGraph V)
    (A B : Finset V) (hAB : Disjoint A B) (hM : ∀ v, M.degree v = 1) :
    let Z := (A ∪ B)ᶜ
    let J := (M.between (A : Set V) (B : Set V)).edgeFinset
    let E := M.edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ Z)
    ∀ K ⊆ J, K.card = J.card % 2 →
      E ∪ K ⊆ M.edgeFinset ∧ boundaryIncidences (E ∪ K) A % 2 = A.card % 2 := by
  intro Z J E K hK hParity
  have hJM : J ⊆ M.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono between_le he
  have hEM : E ⊆ M.edgeFinset := filter_subset _ _
  have hKept : E ∪ K ⊆ M.edgeFinset := union_subset hEM (hK.trans hJM)
  refine ⟨hKept,?_⟩
  let F := M.edgeFinset \ (E ∪ K)
  have hTotal : boundaryIncidences M.edgeFinset A = A.card := by
    simp only [boundaryIncidences_eq_degree_sum,hM,sum_const,Nat.nsmul_eq_mul,mul_one]
  have hSum : boundaryIncidences F A + boundaryIncidences (E ∪ K) A = A.card := by
    unfold boundaryIncidences
    rw [sum_sdiff hKept]
    exact hTotal
  have hJZ : Disjoint J E := by
    apply Finset.disjoint_left.mpr
    intro e he hz
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hAdj : (M.between (A : Set V) (B : Set V)).Adj x y := by
        simpa only [J,mem_edgeFinset,mem_edgeSet] using he
      have hs := (between_adj.mp hAdj).2
      obtain ⟨v,hv,hzMem⟩ := (mem_filter.mp hz).2
      have hxy : x ∈ A ∪ B ∧ y ∈ A ∪ B := hs.elim
        (fun h => ⟨mem_union_left _ h.1,mem_union_right _ h.2⟩)
        (fun h => ⟨mem_union_right _ h.1,mem_union_left _ h.2⟩)
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact (mem_compl.mp hzMem) hxy.1
      · exact (mem_compl.mp hzMem) hxy.2
  have hOddFilter : (F.filter fun e => Odd (A.filter fun v => v ∈ e).card) = J \ K := by
    ext e
    constructor
    · intro he
      obtain ⟨heF,hOdd⟩ := mem_filter.mp he
      obtain ⟨heM,hOut⟩ := mem_sdiff.mp heF
      have hIn (v) (hv : v ∈ e) : v ∈ A ∪ B := by
        by_contra h
        exact hOut (mem_union_left _ (mem_filter.mpr ⟨heM,v,hv,mem_compl.mpr h⟩))
      exact mem_sdiff.mpr ⟨(joining_edge_iff_odd_incidence M A B hAB heM hIn).mpr hOdd,
        fun hk => hOut (mem_union_right _ hk)⟩
    · intro he
      obtain ⟨heJ,heK⟩ := mem_sdiff.mp he
      have heM := hJM heJ
      have hNoE := fun h => Finset.disjoint_left.mp hJZ heJ h
      have hIn (v) (hv : v ∈ e) : v ∈ A ∪ B := by
        by_contra h
        exact hNoE (mem_filter.mpr ⟨heM,v,hv,mem_compl.mpr h⟩)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨heM,fun h => (mem_union.mp h).elim hNoE heK⟩,
        (joining_edge_iff_odd_incidence M A B hAB heM hIn).mp heJ⟩
  have hEven : Even (boundaryIncidences F A) := by
    unfold boundaryIncidences
    rw [Finset.even_sum_iff_even_card_odd,hOddFilter,card_sdiff_of_subset hK,hParity]
    exact ⟨J.card/2,by omega⟩
  obtain ⟨n,hn⟩ := hEven
  omega

/-- Keep the edges meeting the exceptional set and one joining edge
exactly when the joining count is odd. The same compressed matching
has the correct coverage parity in both cores. -/
theorem exists_boundary_compression (M : SimpleGraph V)
    (A B : Finset V) (hAB : Disjoint A B) (hM : ∀ v, M.degree v = 1) :
    let Z := (A ∪ B)ᶜ
    let J := (M.between (A : Set V) (B : Set V)).edgeFinset
    let E := M.edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ Z)
    ∃ K ⊆ J, K.card = J.card % 2 ∧ E ∪ K ⊆ M.edgeFinset ∧
      boundaryIncidences (E ∪ K) A % 2 = A.card % 2 ∧
      boundaryIncidences (E ∪ K) B % 2 = B.card % 2 := by
  intro Z J E
  obtain ⟨K,hK,hParity⟩ := exists_subset_card_eq (Nat.mod_le J.card 2)
  obtain ⟨hSub,hA⟩ := boundary_compression_first_core M A B hAB hM K hK hParity
  have hJ : (M.between (B : Set V) (A : Set V)).edgeFinset = J := by
    ext e
    simp only [J,mem_edgeFinset,between_comm (s := (B : Set V)) (t := (A : Set V))]
  obtain ⟨_,hB⟩ := boundary_compression_first_core M B A hAB.symm hM K
    (by simpa only [hJ] using hK) (by simpa only [hJ] using hParity)
  refine ⟨K,hK,hParity,hSub,hA,?_⟩
  simpa only [E,Z,union_comm B A] using hB

/-- An edge crosses a cut if its two endpoints lie on opposite sides. -/
def boundaryCrosses (X : Finset V) (e : Sym2 V) : Prop :=
  (∃ v ∈ e, v ∈ X) ∧ (∃ v ∈ e, v ∉ X)

private theorem joining_edge_crossing (M : SimpleGraph V) (A B X : Finset V)
    (a b : Bool) (hAB : Disjoint A B)
    (hA : ∀ v ∈ A, v ∈ X ↔ a = true) (hB : ∀ v ∈ B, v ∈ X ↔ b = true)
    {e : Sym2 V} (he : e ∈ M.edgeFinset) (hInside : ∀ v ∈ e, v ∈ A ∪ B) :
    boundaryCrosses X e ↔ a ≠ b ∧ e ∈ (M.between (A : Set V) (B : Set V)).edgeFinset := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    have hx := mem_union.mp (hInside x (by simp))
    have hy := mem_union.mp (hInside y (by simp))
    have hadj : M.Adj x y := by simpa only [mem_edgeFinset,mem_edgeSet] using he
    simp only [boundaryCrosses,Sym2.mem_iff,mem_edgeFinset,mem_edgeSet,between_adj,mem_coe,
      hadj,true_and]
    have hEndpoints (p : V → Prop) : (∃ v, (v = x ∨ v = y) ∧ p v) ↔ p x ∨ p y := by
      constructor
      · rintro ⟨v,hv,h⟩
        rcases hv with rfl | rfl
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h|h)
        · exact ⟨x,Or.inl rfl,h⟩
        · exact ⟨y,Or.inr rfl,h⟩
    rw [hEndpoints,hEndpoints]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · simp [hA x hx,hA y hy,hx,hy,
        show x ∉ B from fun h => Finset.disjoint_left.mp hAB hx h,
        show y ∉ B from fun h => Finset.disjoint_left.mp hAB hy h]
    · cases a <;> cases b <;> simp [hA x hx,hB y hy,hx,hy]
    · cases a <;> cases b <;> simp [hB x hx,hA y hy,hx,hy]
    · simp [hB x hx,hB y hy,hx,hy,
        show x ∉ A from fun h => Finset.disjoint_left.mp hAB h hx,
        show y ∉ A from fun h => Finset.disjoint_left.mp hAB h hy]

/-- In a perfect matching, the number of copies crossing a shore has
the parity of its order. -/
theorem boundary_matching_cut_parity (M : SimpleGraph V)
    (hPerfect : ∀ v, ∃! u, M.Adj v u) (X : Finset V) :
    (M.edgeFinset.filter (boundaryCrosses X)).card % 2 = X.card % 2 := by
  have hDegree (v : V) : M.degree v = 1 := by
    obtain ⟨u,hu,hUnique⟩ := hPerfect v
    rw [← card_neighborFinset_eq_degree,card_eq_one]
    refine ⟨u,eq_singleton_iff_unique_mem.mpr ⟨(mem_neighborFinset M v u).mpr hu,?_⟩⟩
    intro w hw
    exact hUnique w ((mem_neighborFinset M v w).mp hw)
  have hDis : Disjoint X Xᶜ := disjoint_compl_right
  have hFilter : (M.edgeFinset.filter (fun e => Odd (X.filter fun v => v ∈ e).card)) =
      M.edgeFinset.filter (boundaryCrosses X) := by
    ext e
    simp only [mem_filter]
    apply and_congr_right
    intro he
    have hIn (v) (_ : v ∈ e) : v ∈ X ∪ Xᶜ := by simp
    have hj := joining_edge_iff_odd_incidence M X Xᶜ hDis he hIn
    have hx := joining_edge_crossing M X Xᶜ X true false hDis
      (fun v hv => by simp [hv]) (fun v hv => by simpa using hv) he hIn
    exact hj.symm.trans (by simpa using hx.symm)
  have hInc : boundaryIncidences M.edgeFinset X = X.card := by
    simp only [boundaryIncidences_eq_degree_sum,hDegree,sum_const,Nat.nsmul_eq_mul,mul_one]
  have hEven : Even X.card ↔ Even ((M.edgeFinset.filter (boundaryCrosses X)).card) := by
    rw [← hInc, boundaryIncidences,Finset.even_sum_iff_even_card_odd,hFilter]
  rw [Nat.even_iff,Nat.even_iff] at hEven
  omega

theorem boundary_matching_cut_odd (M : SimpleGraph V)
    (hPerfect : ∀ v, ∃! u, M.Adj v u) (X : Finset V) (hOdd : Odd X.card) :
    Odd ((M.edgeFinset.filter (boundaryCrosses X)).card) := by
  rw [Nat.odd_iff,boundary_matching_cut_parity M hPerfect X]
  exact Nat.odd_iff.mp hOdd

/-- For a cut made of whole cores and exceptional singletons, only
joining edges contribute to the correction after compression. -/
theorem boundary_compression_cut_count (M : SimpleGraph V)
    (A B X : Finset V) (a b : Bool) (hAB : Disjoint A B)
    (hA : ∀ v ∈ A, v ∈ X ↔ a = true) (hB : ∀ v ∈ B, v ∈ X ↔ b = true) :
    let Z := (A ∪ B)ᶜ
    let J := (M.between (A : Set V) (B : Set V)).edgeFinset
    let E := M.edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ Z)
    ∀ K ⊆ J,
      (M.edgeFinset.filter (boundaryCrosses X)).card =
        ((E ∪ K).filter (boundaryCrosses X)).card + (if a ≠ b then J.card-K.card else 0) := by
  intro Z J E K hK
  have hJM : J ⊆ M.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono between_le he
  have hKept : E ∪ K ⊆ M.edgeFinset := union_subset (filter_subset _ _) (hK.trans hJM)
  let F := M.edgeFinset \ (E ∪ K)
  have hEq : F.filter (boundaryCrosses X) = if a ≠ b then J \ K else ∅ := by
    ext e
    constructor
    · intro he
      obtain ⟨hF,hX⟩ := mem_filter.mp he
      obtain ⟨heM,hOut⟩ := mem_sdiff.mp hF
      have hIn (v) (hv : v ∈ e) : v ∈ A ∪ B := by
        by_contra h
        exact hOut (mem_union_left _ (mem_filter.mpr ⟨heM,v,hv,mem_compl.mpr h⟩))
      obtain ⟨hab,heJ⟩ := (joining_edge_crossing M A B X a b hAB hA hB heM hIn).mp hX
      rw [ite_eq_left hab]
      exact mem_sdiff.mpr ⟨heJ,fun hk => hOut (mem_union_right _ hk)⟩
    · intro he
      by_cases hab : a ≠ b
      · rw [ite_eq_left hab] at he
        obtain ⟨heJ,heK⟩ := mem_sdiff.mp he
        have heM := hJM heJ
        have hIn (v) (hv : v ∈ e) : v ∈ A ∪ B := by
          induction e using Sym2.inductionOn with
          | hf x y =>
            have hAdj : (M.between (A : Set V) (B : Set V)).Adj x y := by
              simpa only [J,mem_edgeFinset,mem_edgeSet] using heJ
            have hs := (between_adj.mp hAdj).2
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact hs.elim (fun h => mem_union_left _ h.1) (fun h => mem_union_right _ h.1)
            · exact hs.elim (fun h => mem_union_right _ h.2) (fun h => mem_union_left _ h.2)
        have hNoE : e ∉ E := by
          intro hE
          obtain ⟨v,hv,hz⟩ := (mem_filter.mp hE).2
          exact (mem_compl.mp hz) (hIn v hv)
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨heM,fun h => (mem_union.mp h).elim hNoE heK⟩,
          (joining_edge_crossing M A B X a b hAB hA hB heM hIn).mpr ⟨hab,heJ⟩⟩
      · simp [hab] at he
  have hSub := filter_subset_filter (p := boundaryCrosses X) hKept
  have hDiff : (M.edgeFinset.filter (boundaryCrosses X)) \ (E ∪ K).filter (boundaryCrosses X) =
      F.filter (boundaryCrosses X) := by
    ext e
    simp only [F,mem_sdiff,mem_filter]
    tauto
  have hCard := card_sdiff_add_card_eq_card hSub
  rw [hDiff,hEq] at hCard
  by_cases hab : a ≠ b <;> simp [hab,card_sdiff_of_subset hK,add_comm] at hCard ⊢ <;> exact hCard.symm

/-- The compressed cut statistic uses the exceptional pairs, the
core of each unpaired exceptional vertex, and the joining parity. -/
noncomputable def boundaryPatternCut {Z : Type*} [Fintype Z]
    (P : BoundaryPattern Z) (T : Finset Z) (a b : Bool) : ℕ :=
  (P.internalPairs.filter (fun p => boundaryCrosses T p.val)).card +
    (univ.filter (fun z : Z =>
      (¬ ∃ p ∈ P.internalPairs, z ∈ p.val) ∧
        ((z ∈ T) ↔ (if P.assignedSecond z then b else a) = false))).card +
    (if a ≠ b ∧ P.joiningOdd = true then 1 else 0)

omit [Fintype V] in
theorem boundaryCrosses_mk (X : Finset V) (x y : V) :
    boundaryCrosses X s(x,y) ↔ ((x ∈ X) ↔ y ∉ X) := by
  simp only [boundaryCrosses,Sym2.mem_iff]
  constructor
  · rintro ⟨⟨v,hv,hvX⟩,⟨w,hw,hwX⟩⟩
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> tauto
  · intro h
    by_cases hx : x ∈ X
    · exact ⟨⟨x,Or.inl rfl,hx⟩,⟨y,Or.inr rfl,h.mp hx⟩⟩
    · have hy : y ∈ X := by by_contra hn; exact hx (h.mpr hn)
      exact ⟨⟨y,Or.inr rfl,hy⟩,⟨x,Or.inl rfl,hx⟩⟩

set_option maxHeartbeats 850000 in
/-- For a cut that contains or excludes each core as a whole, its
compressed crossing count is determined by the extracted pattern. -/
theorem boundary_compressed_cut_is_pattern_statistic (M : SimpleGraph V)
    (A B X : Finset V) (a b : Bool) (hAB : Disjoint A B)
    (hA : ∀ v ∈ A, v ∈ X ↔ a = true) (hB : ∀ v ∈ B, v ∈ X ↔ b = true)
    (hM : ∀ x, ∃! y, M.Adj x y) :
    let Z := (A ∪ B)ᶜ
    let J := (M.between (A : Set V) (B : Set V)).edgeFinset
    let E := M.edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ Z)
    let T := (univ : Finset ↥Z).filter fun z => z.val ∈ X
    ∀ K ⊆ J, K.card = J.card % 2 →
      ((E ∪ K).filter (boundaryCrosses X)).card =
        boundaryPatternCut (boundaryPatternOfMatching M A B Z) T a b := by
  intro Z J E T K hK hParity
  let P := boundaryPatternOfMatching M A B Z
  let F := E.filter (boundaryCrosses X)
  let inside (e : Sym2 V) := ∀ v ∈ e, v ∈ Z
  have hT (z : ↥Z) : z ∈ T ↔ z.val ∈ X := by simp [T]
  have hM' := hM
  choose mate hAdj hUnique using hM'
  have hAnn (z : ↥Z) :
      (¬ ∃ p ∈ P.internalPairs, z ∈ p.val) ↔ mate z.val ∉ Z := by
    constructor
    · intro h hz
      let w : ↥Z := ⟨mate z.val,hz⟩
      have hzw : z ≠ w := fun he => (hAdj z.val).ne (congrArg Subtype.val he)
      exact h ⟨⟨s(z,w),by simpa using hzw⟩,
        (boundaryPattern_internalPair M A B Z z w hzw).mpr (hAdj z.val),by simp⟩
    · rintro hz ⟨⟨p,hp⟩,hpP,hzP⟩
      induction p using Sym2.inductionOn with
      | hf x y =>
        have hxy : x ≠ y := by simpa using hp
        have ha := (boundaryPattern_internalPair M A B Z x y hxy).mp hpP
        rcases Sym2.mem_iff.mp hzP with he | he
        · rw [he] at hz
          exact hz ((hUnique x.val y.val ha) ▸ y.property)
        · rw [he] at hz
          exact hz ((hUnique y.val x.val ha.symm) ▸ x.property)
  have hUnion : A ∪ B ∪ Z = univ := union_compl _
  have hMateX (z : ↥Z) (hz : mate z.val ∉ Z) :
      mate z.val ∈ X ↔ (if P.assignedSecond z then b else a) = true := by
    cases hs : P.assignedSecond z with
    | false =>
      obtain ⟨w,hw,hwAdj⟩ := (boundaryPattern_assignedFirst M A B Z hUnion hAB hM z
        (fun y hy ha => hz ((hUnique z.val y ha) ▸ hy))).mp hs
      have hm : mate z.val ∈ A := (hUnique z.val w hwAdj) ▸ hw
      simpa only [hs,Bool.false_eq_true,ite_false] using hA _ hm
    | true =>
      obtain ⟨w,hw,hwAdj⟩ := (boundaryPattern_assignedSecond M A B Z z).mp hs
      have hm : mate z.val ∈ B := (hUnique z.val w hwAdj) ▸ hw
      simpa only [hs,ite_true] using hB _ hm
  have hExt (z : ↥Z) (hz : mate z.val ∉ Z) :
      boundaryCrosses X s(z.val,mate z.val) ↔
        ((z ∈ T) ↔ (if P.assignedSecond z then b else a) = false) := by
    rw [boundaryCrosses_mk,hT,hMateX z hz,Bool.not_eq_true]
  have hInternal : (P.internalPairs.filter (fun p => boundaryCrosses T p.val)).card =
      (F.filter inside).card := by
    apply card_bij (fun p _ => Sym2.map Subtype.val p.val)
    · rintro ⟨p,hp⟩ h
      induction p using Sym2.inductionOn with
      | hf x y =>
        obtain ⟨hPair,hCut⟩ := mem_filter.mp h
        have hxy : x ≠ y := by simpa using hp
        have ha := (boundaryPattern_internalPair M A B Z x y hxy).mp hPair
        rw [boundaryCrosses_mk,hT,hT] at hCut
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,x.val,by simp,x.property⟩,
          (boundaryCrosses_mk X _ _).mpr hCut⟩,?_⟩
        · simpa only [Sym2.map_mk,mem_edgeFinset,mem_edgeSet] using ha
        · intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact x.property
          · exact y.property
    · intro p _ q _ h
      exact Subtype.ext (Sym2.map.injective Subtype.val_injective h)
    · intro e he
      induction e using Sym2.inductionOn with
      | hf x y =>
        obtain ⟨heF,heIn⟩ := mem_filter.mp he
        obtain ⟨heE,heCut⟩ := mem_filter.mp heF
        let u : ↥Z := ⟨x,heIn x (by simp)⟩
        let v : ↥Z := ⟨y,heIn y (by simp)⟩
        have ha : M.Adj x y := by simpa only [mem_edgeFinset,mem_edgeSet] using (mem_filter.mp heE).1
        have huv : u ≠ v := fun heq => ha.ne (congrArg Subtype.val heq)
        refine ⟨⟨s(u,v),by simpa using huv⟩,mem_filter.mpr ⟨
          (boundaryPattern_internalPair M A B Z u v huv).mpr ha,?_⟩,rfl⟩
        rw [boundaryCrosses_mk,hT,hT]
        exact (boundaryCrosses_mk X x y).mp heCut
  have hExternal : (univ.filter (fun z : ↥Z =>
        (¬ ∃ p ∈ P.internalPairs, z ∈ p.val) ∧
          ((z ∈ T) ↔ (if P.assignedSecond z then b else a) = false))).card =
      (F.filter (fun e => ¬ inside e)).card := by
    apply card_bij (fun z _ => s(z.val,mate z.val))
    · intro z hz
      obtain ⟨hu,hCross⟩ := (mem_filter.mp hz).2
      have hm := (hAnn z).mp hu
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,z.val,by simp,z.property⟩,
        (hExt z hm).mpr hCross⟩,fun h => hm (h _ (by simp))⟩
      simpa only [mem_edgeFinset,mem_edgeSet] using hAdj z.val
    · intro x hx y hy hxy
      have hh : x.val ∈ s(y.val,mate y.val) := hxy ▸ (by simp : x.val ∈ s(x.val,mate x.val))
      exact Subtype.ext ((Sym2.mem_iff.mp hh).resolve_right (fun h =>
        (hAnn y).mp (mem_filter.mp hy).2.1 (h ▸ x.property)))
    · intro e he
      obtain ⟨⟨⟨heM,w,hwe,hwZ⟩,heX⟩,heForget⟩ :=
        (mem_filter.mp he).imp_left (fun h => (mem_filter.mp h).imp_left mem_filter.mp)
      let z : ↥Z := ⟨w,hwZ⟩
      have heEq : s(z.val,mate z.val) = e := by
        induction e using Sym2.inductionOn with
        | hf x y =>
          have ha : M.Adj x y := by simpa only [mem_edgeFinset,mem_edgeSet] using heM
          change s(w,mate w) = s(x,y)
          rcases Sym2.mem_iff.mp hwe with hw | hw
          · rw [hw,← hUnique x y ha]
          · rw [hw,← hUnique y x ha.symm,Sym2.eq_swap]
      have hm : mate z.val ∉ Z := by
        intro hmZ
        apply heForget
        rw [← heEq]
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact z.property
        · exact hmZ
      exact ⟨z,mem_filter.mpr ⟨mem_univ _,(hAnn z).mpr hm,(hExt z hm).mp (heEq ▸ heX)⟩,heEq⟩
  have hF : F.card = (F.filter inside).card + (F.filter (fun e => ¬ inside e)).card :=
    (card_filter_add_card_filter_not (s := F) inside).symm
  have hIn {e : Sym2 V} (he : e ∈ J) (v : V) (hv : v ∈ e) : v ∈ A ∪ B := by
    induction e using Sym2.inductionOn with
    | hf x y =>
      have ha : (M.between (A : Set V) (B : Set V)).Adj x y := by
        simpa only [J,mem_edgeFinset,mem_edgeSet] using he
      have hs := (between_adj.mp ha).2
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hs.elim (fun h => mem_union_left _ h.1) (fun h => mem_union_right _ h.1)
      · exact hs.elim (fun h => mem_union_right _ h.2) (fun h => mem_union_left _ h.2)
  have hDis : Disjoint E K := by
    apply Finset.disjoint_left.mpr
    intro e he hk
    obtain ⟨v,hv,hz⟩ := (mem_filter.mp he).2
    exact (mem_compl.mp hz) (hIn (hK hk) v hv)
  have hCutK : (K.filter (boundaryCrosses X)).card =
      if a ≠ b ∧ P.joiningOdd = true then 1 else 0 := by
    have hCross {e : Sym2 V} (he : e ∈ K) : boundaryCrosses X e ↔ a ≠ b := by
      have hj := hK he
      have heM : e ∈ M.edgeFinset := by
        rw [mem_edgeFinset] at hj ⊢
        exact edgeSet_mono between_le hj
      exact (joining_edge_crossing M A B X a b hAB hA hB heM (hIn (hK he))).trans (and_iff_left (hK he))
    have hKFilter : K.filter (boundaryCrosses X) = if a ≠ b then K else ∅ := by
      ext e
      by_cases he : e ∈ K
      · by_cases hab : a ≠ b <;> simp [he,hCross he,hab]
      · by_cases hab : a ≠ b <;> simp [he,hab]
    have hb := boundaryPattern_joiningOdd M A B Z
    change (P.joiningOdd = true ↔ Odd J.card) at hb
    by_cases hab : a ≠ b
    · rw [hKFilter,ite_eq_left hab,hParity]
      by_cases ho : Odd J.card
      · simp [hab,hb.mpr ho,Nat.odd_iff.mp ho]
      · have hn : P.joiningOdd ≠ true := fun h => ho (hb.mp h)
        simp [hab,hn,Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)]
    · simp [hKFilter,hab]
  have hUnion : (E ∪ K).filter (boundaryCrosses X) = F ∪ K.filter (boundaryCrosses X) :=
    filter_union _ _ _
  have hDis' : Disjoint F (K.filter (boundaryCrosses X)) :=
    hDis.mono (filter_subset _ _) (filter_subset _ _)
  rw [hUnion,card_union_of_disjoint hDis']
  unfold boundaryPatternCut
  change _ = (P.internalPairs.filter (fun p => boundaryCrosses T p.val)).card + _ + _
  rw [hF,← hInternal,← hExternal,hCutK]
  simp only [P]
  congr!

end Compression

/-- Compression preserves the parity of a whole cut. -/
theorem boundaryPatternCut_parity_of_perfect_matching (M : SimpleGraph V)
    (A B X : Finset V) (a b : Bool) (hAB : Disjoint A B)
    (hA : ∀ v ∈ A, v ∈ X ↔ a = true) (hB : ∀ v ∈ B, v ∈ X ↔ b = true)
    (hM : ∀ v, ∃! u, M.Adj v u) :
    let Z := (A ∪ B)ᶜ
    let T := (univ : Finset ↥Z).filter (fun z => z.val ∈ X)
    boundaryPatternCut (boundaryPatternOfMatching M A B Z) T a b % 2 = X.card % 2 := by
  intro Z T
  let J := (M.between (A : Set V) (B : Set V)).edgeFinset
  obtain ⟨K,hK,hParity⟩ := exists_subset_card_eq (s := J) (Nat.mod_le J.card 2)
  have hCount := boundary_compression_cut_count M A B X a b hAB hA hB K hK
  have hStat := boundary_compressed_cut_is_pattern_statistic M A B X a b hAB hA hB hM K hK hParity
  rw [hStat] at hCount
  change (M.edgeFinset.filter (boundaryCrosses X)).card =
    boundaryPatternCut (boundaryPatternOfMatching M A B Z) T a b +
      (if a ≠ b then J.card - K.card else 0) at hCount
  have hCutParity := boundary_matching_cut_parity M hM X
  have hEven : Even (if a ≠ b then J.card - K.card else 0) := by
    by_cases hab : a ≠ b
    · rw [ite_eq_left hab,hParity]
      exact ⟨J.card / 2,by omega⟩
    · simp [hab]
  obtain ⟨j,hj⟩ := hEven
  omega

theorem boundaryPatternCut_odd_of_perfect_matching (M : SimpleGraph V)
    (A B X : Finset V) (a b : Bool) (hAB : Disjoint A B)
    (hA : ∀ v ∈ A, v ∈ X ↔ a = true) (hB : ∀ v ∈ B, v ∈ X ↔ b = true)
    (hM : ∀ v, ∃! u, M.Adj v u) (hOdd : Odd X.card) :
    let Z := (A ∪ B)ᶜ
    let T := (univ : Finset ↥Z).filter (fun z => z.val ∈ X)
    Odd (boundaryPatternCut (boundaryPatternOfMatching M A B Z) T a b) := by
  rw [Nat.odd_iff]
  exact (boundaryPatternCut_parity_of_perfect_matching M A B X a b hAB hA hB hM).trans
    (Nat.odd_iff.mp hOdd)

section Weights

variable {Z I : Type*} [Fintype Z] [Fintype I]

/-- Total weight of the matchings that realize one boundary pattern. -/
noncomputable def boundaryPatternWeight (pattern : I → BoundaryPattern Z)
    (weight : I → ℝ) (P : BoundaryPattern Z) : ℝ :=
  ∑ i ∈ univ.filter (fun i => pattern i = P), weight i

theorem sum_boundaryPatternWeight (pattern : I → BoundaryPattern Z) (weight : I → ℝ) :
    (∑ P, boundaryPatternWeight pattern weight P) = ∑ i, weight i := by
  simp only [boundaryPatternWeight, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [eq_comm]

/-- Regroup a statistic that depends only on the boundary pattern,
as in the first term of the cut identity (5.18). -/
theorem sum_weighted_boundaryPattern_statistic (pattern : I → BoundaryPattern Z)
    (weight : I → ℝ) (stat : BoundaryPattern Z → ℝ) :
    (∑ P, boundaryPatternWeight pattern weight P * stat P) =
      ∑ i, weight i * stat (pattern i) := by
  simp only [boundaryPatternWeight,sum_mul,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [eq_comm]

/-- Weighted cut accounting for (5.18). Once the crossing count
of each compressed matching is identified with its pattern statistic,
the joining correction is the original joining mass minus the weight
of patterns of odd joining parity. -/
theorem weighted_boundary_compression_cut_count {V : Type*} [Fintype V]
    {A B X : Finset V} (a b : Bool) (hAB : Disjoint A B)
    (hA : ∀ v ∈ A, v ∈ X ↔ a = true) (hB : ∀ v ∈ B, v ∈ X ↔ b = true)
    (M : I → SimpleGraph V) (weight : I → ℝ)
    (stat : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V) → ℕ) :
    let Z := (A ∪ B)ᶜ
    let J := fun i => ((M i).between (A : Set V) (B : Set V)).edgeFinset
    let E := fun i => (M i).edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ Z)
    let pat := fun i => boundaryPatternOfMatching (M i) A B Z
    ∀ K : I → Finset (Sym2 V),
      (∀ i, K i ⊆ J i) → (∀ i, (K i).card = (J i).card % 2) →
      (∀ i, ((E i ∪ K i).filter (boundaryCrosses X)).card = stat (pat i)) →
      (∑ i, weight i * ((M i).edgeFinset.filter (boundaryCrosses X)).card) =
        (∑ P, boundaryPatternWeight pat weight P * (stat P : ℝ)) +
          (if a ≠ b then
            (∑ i, weight i * (J i).card) -
              ∑ P, boundaryPatternWeight pat weight P * (if P.joiningOdd then 1 else 0)
           else 0) := by
  intro Z J E pat K hSub hMod hStat
  have hBit (i : I) : ((K i).card : ℝ) = if (pat i).joiningOdd then 1 else 0 := by
    have hb := boundaryPattern_joiningOdd (M i) A B Z
    change ((pat i).joiningOdd = true ↔ Odd (J i).card) at hb
    by_cases ho : Odd (J i).card
    · rw [ite_eq_left (hb.mpr ho),hMod,Nat.odd_iff.mp ho]
      exact Nat.cast_one
    · have hFalse : (pat i).joiningOdd = false := by
        rw [← Bool.not_eq_true]
        exact fun h => ho (hb.mp h)
      have hEven := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
      simp only [hFalse,Bool.false_eq_true,ite_false,hMod,hEven,Nat.cast_zero]
  have hCut (i : I) := boundary_compression_cut_count (M i) A B X a b hAB hA hB (K i) (hSub i)
  simp only [sum_weighted_boundaryPattern_statistic]
  by_cases hab : a ≠ b
  · rw [ite_eq_left hab]
    calc
      _ = ∑ i, weight i * ((stat (pat i):ℝ) + ((J i).card:ℝ) - ((K i).card:ℝ)) := by
        apply sum_congr rfl
        intro i _
        have hc := hCut i
        rw [ite_eq_left hab] at hc
        rw [hc, hStat i, Nat.cast_add, Nat.cast_sub (card_le_card (hSub i))]
        ring
      _ = _ := by simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,hBit]; ring
  · rw [ite_eq_right hab,add_zero]
    apply sum_congr rfl
    intro i _
    have hc := hCut i
    rw [ite_eq_right hab,add_zero] at hc
    rw [hc,hStat i]

/-- The maximum-weight pattern used in Corollary 5.19 has the stated
fraction of the total weight. The finite sum runs over the full
encoding, so patterns with no realizing matching have weight zero. -/
theorem exists_boundaryPattern_weight_ge_average (pattern : I → BoundaryPattern Z) (weight : I → ℝ) :
    ∃ P, (∑ i, weight i) / boundaryPatternBound (Fintype.card Z) ≤
      boundaryPatternWeight pattern weight P := by
  have hn : 0 < boundaryPatternBound (Fintype.card Z) := by unfold boundaryPatternBound; positivity
  by_contra! h
  have hne : (univ : Finset (BoundaryPattern Z)).Nonempty :=
    card_pos.mp (by rw [card_univ,boundaryPattern_card]; exact hn)
  have hLt := sum_lt_sum_of_nonempty hne (fun P _ => h P)
  rw [sum_boundaryPatternWeight] at hLt
  simp only [sum_const,nsmul_eq_mul,card_univ,boundaryPattern_card] at hLt
  rw [mul_div_cancel₀ _ (by exact_mod_cast hn.ne')] at hLt
  exact (lt_irrefl _ hLt)

end Weights

end OverfullWork.ChenShan
