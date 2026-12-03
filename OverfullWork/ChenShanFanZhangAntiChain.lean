module

public import OverfullWork.ChenShanFanZhangMinimal

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- Counts transitions from outside the shore to inside along the path. -/
def shoreRises : Bool → List Bool → ℕ
  | _, [] => 0
  | a, b :: tail => (if !a && b then 1 else 0) + shoreRises b tail

/-- Counts crossings between consecutive vertices and on the closing
edge to the root, which lies outside the shore. -/
def shoreCrossings : Bool → List Bool → ℕ
  | a, [] => if a then 1 else 0
  | a, b :: tail => (if a = b then 0 else 1) + shoreCrossings b tail

theorem shoreCrossings_eq_twice_rises_add (a : Bool) (tail : List Bool) :
    shoreCrossings a tail = 2 * shoreRises a tail + if a then 1 else 0 := by
  induction tail generalizing a with
  | nil => simp [shoreCrossings,shoreRises]
  | cons b tail ih =>
    rw [shoreCrossings,shoreRises,ih]
    cases a <;> cases b <;> simp <;> omega

theorem shoreRises_zero_iff_isChain (a : Bool) (tail : List Bool) :
    shoreRises a tail = 0 ↔ (a :: tail).IsChain (fun x y => y = true → x = true) := by
  induction tail generalizing a with
  | nil => simp [shoreRises]
  | cons b tail ih =>
    rw [shoreRises,Nat.add_eq_zero_iff,List.isChain_cons_cons,← ih b]
    cases a <;> cases b <;> simp

/-- The bad circuit is cut in at least twice its number of marked
crossings. Equality means no rise after its first edge. -/
theorem bad_circuit_shore_crossing_counts (a : Bool) (tail : List Bool) :
    (2 * (if a then 1 else 0) ≤ shoreCrossings false (a :: tail)) ∧
    (shoreCrossings false (a :: tail) = 2 * (if a then 1 else 0) ↔
      (a :: tail).IsChain (fun x y => y = true → x = true)) := by
  rw [shoreCrossings_eq_twice_rises_add,shoreRises]
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero,Bool.not_false,Bool.true_and]
  constructor
  · omega
  · rw [← shoreRises_zero_iff_isChain]
    omega

def shoreLast : Bool → List Bool → Bool
  | a, [] => a
  | _, b :: tail => shoreLast b tail

private theorem shoreLast_mem (a : Bool) (tail : List Bool) : shoreLast a tail ∈ a :: tail := by
  induction tail generalizing a with
  | nil => simp [shoreLast]
  | cons b tail ih => exact List.mem_cons_of_mem _ (ih b)

private theorem shoreLast_le_rises (a : Bool) (tail : List Bool) :
    (if shoreLast a tail then 1 else 0) ≤ shoreRises a tail + if a then 1 else 0 := by
  induction tail generalizing a with
  | nil => simp only [shoreLast,shoreRises,zero_add]; exact Nat.le_refl _
  | cons b tail ih =>
    rw [shoreLast,shoreRises]
    have h := ih b
    generalize shoreLast b tail = z at h ⊢
    cases a <;> cases b <;> cases z <;> simp at h ⊢ <;> omega

private theorem all_true_of_chain_of_last_true (a : Bool) (tail : List Bool)
    (h : (a :: tail).IsChain (fun x y => y = true → x = true)) (hLast : shoreLast a tail = true) :
    ∀ b ∈ a :: tail, b = true := by
  induction tail generalizing a with
  | nil => simpa [shoreLast] using hLast
  | cons b tail ih =>
    obtain ⟨hab,hTail⟩ := List.isChain_cons_cons.mp h
    have ht := ih b hTail hLast
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab (ht b List.mem_cons_self)
    · exact ht x hx

private theorem chain_of_all_true (L : List Bool) (h : ∀ b ∈ L, b = true) :
    L.IsChain (fun x y => y = true → x = true) := by
  induction L using List.twoStepInduction with
  | nil => exact .nil
  | singleton a => exact .singleton _
  | cons_cons a b L _ ih =>
    exact .cons_cons (fun _ => h _ List.mem_cons_self)
      (ih b (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- In the distinguished circuit both root edges are marked. Its
surplus reaches two exactly when every nonroot vertex is in the shore. -/
theorem distinguished_circuit_shore_crossing_counts (a : Bool) (tail : List Bool) :
    let marked : ℕ := (if a then 1 else 0) + (if shoreLast a tail then 1 else 0)
    let total := shoreCrossings false (a :: tail)
    (2 * marked ≤ total + 2) ∧
    (2 * marked = total + 2 ↔ ∀ b ∈ a :: tail, b = true) := by
  intro marked total
  have hc : total = 2 * ((if a then 1 else 0) + shoreRises a tail) := by
    rw [show total = shoreCrossings false (a :: tail) from rfl,shoreCrossings_eq_twice_rises_add,shoreRises]
    simp
  have hLast := shoreLast_le_rises a tail
  refine ⟨?_,?_⟩
  · change 2 * ((if a then 1 else 0) + (if shoreLast a tail then 1 else 0)) ≤ total + 2
    split <;> omega
  · constructor
    · intro he
      have hShape : shoreRises a tail = 0 ∧ shoreLast a tail = true := by
        change 2 * ((if a then 1 else 0) + (if shoreLast a tail then 1 else 0)) = total + 2 at he
        rw [hc] at he
        cases a <;> cases hL : shoreLast _ tail <;> simp [hL] at he ⊢ <;> omega
      exact all_true_of_chain_of_last_true a tail ((shoreRises_zero_iff_isChain _ _).mp hShape.1) hShape.2
    · intro hAll
      have hRise := (shoreRises_zero_iff_isChain _ _).mpr (chain_of_all_true _ hAll)
      have he := hAll _ (shoreLast_mem a tail)
      change 2 * ((if a then 1 else 0) + (if shoreLast a tail then 1 else 0)) = total + 2
      have ha := hAll a List.mem_cons_self
      rw [he,hc,hRise,ha]
      decide

/-- Consecutive steps along a bad circuit with its root removed. -/
def circuitStep {Q : Type*} (x y : Q) : List Q → Prop
  | [] | [_] => False
  | a :: b :: tail => (x = a ∧ y = b) ∨ circuitStep x y (b :: tail)

theorem circuitStep_mem {Q : Type*} {x y : Q} {L : List Q} (h : circuitStep x y L) :
    x ∈ L ∧ y ∈ L := by
  induction L using List.twoStepInduction with
  | nil => exact h.elim
  | singleton _ => exact h.elim
  | cons_cons a b L _ ih =>
    rcases h with ⟨rfl,rfl⟩ | h
    · simp
    · obtain ⟨hx,hy⟩ := ih b h
      exact ⟨List.mem_cons_of_mem _ hx,List.mem_cons_of_mem _ hy⟩

theorem shore_isChain_iff_steps {Q : Type*} (L : List Q) (X : Finset Q) :
    (L.map (fun v => decide (v ∈ X))).IsChain (fun x y => y = true → x = true) ↔
      ∀ x y, circuitStep x y L → y ∈ X → x ∈ X := by
  induction L using List.twoStepInduction with
  | nil => simp [circuitStep]
  | singleton a => simp [circuitStep]
  | cons_cons a b L _ ih =>
    rw [List.map_cons,List.map_cons,List.isChain_cons_cons]
    change ((decide (b ∈ X) = true → decide (a ∈ X) = true) ∧
      ((b :: L).map (fun v => decide (v ∈ X))).IsChain _) ↔ _
    rw [ih b]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hf,ht⟩ x y (⟨rfl,rfl⟩ | he) hy
      · exact hf hy
      · exact ht _ _ he hy
    · intro h
      exact ⟨fun he => h a b (Or.inl ⟨rfl,rfl⟩) he,fun x y he hy => h x y (Or.inr he) hy⟩

/-- The interior path may have length zero if the starting vertex
also belongs to the terminal set. -/
def HasAdmissibleAntiChain {Q : Type*} (arc : Q → Q → Prop) (start finish : Q → Prop) : Prop :=
  ∃ x y, start x ∧ Relation.ReflTransGen arc x y ∧ finish y

private theorem antiChain_of_no_closed_shore {Q : Type*} [Fintype Q]
    (arc : Q → Q → Prop) (start finish : Q → Prop) :
    HasAdmissibleAntiChain arc start finish ↔
      ¬ ∃ X : Finset Q, (∀ v, start v → v ∉ X) ∧ (∀ v, finish v → v ∈ X) ∧
        (∀ v w, arc v w → w ∈ X → v ∈ X) := by
  constructor
  · rintro ⟨v,w,hStart,hReach,hFinish⟩ ⟨X,hNoStart,hFinishIn,hClosed⟩
    have hBack (a b : Q) (h : Relation.ReflTransGen arc a b) : b ∈ X → a ∈ X := by
      induction h with
      | refl => exact id
      | tail _ hEdge ih => exact fun hb => ih (hClosed _ _ hEdge hb)
    exact hNoStart v hStart (hBack _ _ hReach (hFinishIn w hFinish))
  · intro hNoClosed
    by_contra hNoChain
    let X := (univ : Finset Q).filter (fun v => ∃ w, Relation.ReflTransGen arc v w ∧ finish w)
    apply hNoClosed
    refine ⟨X,?_,?_,?_⟩
    · intro v hv hIn
      obtain ⟨w,hPath,hw⟩ := (mem_filter.mp hIn).2
      exact hNoChain ⟨v,w,hv,hPath,hw⟩
    · intro v hv
      exact mem_filter.mpr ⟨mem_univ _,v,.refl,hv⟩
    · intro v w hEdge hIn
      obtain ⟨z,hPath,hz⟩ := (mem_filter.mp hIn).2
      exact mem_filter.mpr ⟨mem_univ _,z,(Relation.ReflTransGen.single hEdge).trans hPath,hz⟩

/-- Local cut counts in the proof of Fan–Zhang Lemma 5.1. On a cut
that violates the restored class, one distinguished circuit supplies
the entire surplus of two and the others contribute zero. Conversely,
a shore closed under predecessors supplies exactly that surplus. -/
theorem antiChain_iff_restored_cut_inequalities
    {Q I : Type*} [Fintype Q] [Fintype I]
    (arc : Q → Q → Prop) (start finish : Q → Prop) (root : Q) (special : I)
    (hRootArc : ∀ w, ¬ arc root w) (hRootFinish : ¬ finish root)
    (total marked : Finset Q → I → ℕ)
    (hOther : ∀ X, root ∉ X → ∀ i, i ≠ special → 2 * marked X i ≤ total X i)
    (hSpecial : ∀ X, root ∉ X → 2 * marked X special ≤ total X special + 2)
    (hEven : ∀ X, root ∉ X → ∀ i, Even (total X i))
    (hProfile : ∀ X : Finset Q, root ∉ X →
      (((∀ v, start v → v ∉ X) ∧ (∀ v, finish v → v ∈ X) ∧
        (∀ v w, arc v w → w ∈ X → v ∈ X)) ↔
      (2 * marked X special = total X special + 2 ∧
        ∀ i, i ≠ special → 2 * marked X i = total X i))) :
    HasAdmissibleAntiChain arc start finish ↔
      ∀ X, root ∉ X → 2 * (∑ i, marked X i) ≤ ∑ i, total X i := by
  have hStart : HasAdmissibleAntiChain arc start finish ↔
      HasAdmissibleAntiChain arc (fun v => start v ∨ v = root) finish := by
    constructor
    · rintro ⟨a,b,ha,hReach,hb⟩
      exact ⟨a,b,Or.inl ha,hReach,hb⟩
    · rintro ⟨a,b,ha | rfl,hReach,hb⟩
      · exact ⟨a,b,ha,hReach,hb⟩
      · rcases hReach.cases_head with he | ⟨c,hc,_⟩
        · subst b
          exact (hRootFinish hb).elim
        · exact (hRootArc c hc).elim
  rw [hStart,antiChain_of_no_closed_shore]
  have hCut (X : Finset Q) (hRoot : root ∉ X) :
      (∑ i, total X i) < 2 * (∑ i, marked X i) ↔
      (2 * marked X special = total X special + 2 ∧
        ∀ i, i ≠ special → 2 * marked X i = total X i) := by
    let S := (univ : Finset I).erase special
    have hDecomp (f : I → ℕ) : (∑ i, f i) = (∑ i ∈ S, f i) + f special :=
      (sum_erase_add _ _ (mem_univ special)).symm
    have hOtherSum : 2 * (∑ i ∈ S, marked X i) ≤ ∑ i ∈ S, total X i := by
      rw [mul_sum]
      exact sum_le_sum (fun i hi => hOther X hRoot i (mem_erase.mp hi).1)
    rw [hDecomp (total X),hDecomp (marked X)]
    constructor
    · intro hgt
      have ho := hSpecial X hRoot
      have hp := Nat.even_iff.mp (hEven X hRoot special)
      refine ⟨by omega,?_⟩
      intro i hi
      have hS : i ∈ S := mem_erase.mpr ⟨hi,mem_univ _⟩
      have hRemainder : 2 * (∑ j ∈ S.erase i, marked X j) ≤ ∑ j ∈ S.erase i, total X j := by
        rw [mul_sum]
        exact sum_le_sum (fun j hj => hOther X hRoot j (mem_erase.mp (mem_erase.mp hj).2).1)
      have hf := sum_erase_add S (marked X) hS
      have hg := sum_erase_add S (total X) hS
      have hItem := hOther X hRoot i hi
      have hItemEven := Nat.even_iff.mp (hEven X hRoot i)
      omega
    · rintro ⟨hs,ho⟩
      have hOtherEq : 2 * (∑ i ∈ S, marked X i) = ∑ i ∈ S, total X i := by
        rw [mul_sum]
        exact sum_congr rfl (fun i hi => ho i (mem_erase.mp hi).1)
      omega
  constructor
  · intro hNo X hRoot
    by_contra hNoCut
    obtain ⟨hs,hf,ha⟩ := (hProfile X hRoot).mpr ((hCut X hRoot).mp (Nat.lt_of_not_ge hNoCut))
    exact hNo ⟨X,fun _ h => h.elim (hs _) (fun he => he.symm ▸ hRoot),hf,ha⟩
  · rintro hAdm ⟨X,hs,hf,ha⟩
    have hRoot := hs root (Or.inr rfl)
    exact (not_lt_of_ge (hAdm X hRoot))
      ((hCut X hRoot).mpr ((hProfile X hRoot).mp ⟨fun w hw => hs w (Or.inl hw),hf,ha⟩))

/-- The initial step is supplied by a good circuit through the root
other than the distinguished one. -/
def antiChainStart {Q I : Type*} (root : Q) (special : I) (bad : I → Prop)
    (vertices : I → Finset Q) (x : Q) : Prop :=
  x ≠ root ∧ ∃ i, i ≠ special ∧ ¬ bad i ∧ root ∈ vertices i ∧ x ∈ vertices i

/-- Interior steps use good circuits in either direction and bad
circuits in their given order away from the marked copy. Consecutive
steps suffice because the other forward arcs are their shortcuts. -/
def antiChainArc {Q I : Type*} (root : Q) (special : I) (bad : I → Prop)
    (vertices : I → Finset Q) (head : I → Q) (tail : I → List Q) (x y : Q) : Prop :=
  x ≠ root ∧ y ≠ root ∧ ∃ i, i ≠ special ∧
    ((bad i ∧ circuitStep x y (head i :: tail i)) ∨
      (¬ bad i ∧ x ∈ vertices i ∧ y ∈ vertices i))

/-- For an ordered circuit representation, the numerical conditions
in the cut argument follow from the good-, bad-, and distinguished-
circuit crossing counts. The order of a bad circuit starts with the
neighbor along its marked edge. -/
theorem antiChain_iff_restored_cut_inequalities_of_circuit_orders
    {Q I : Type*} [Fintype Q] [Fintype I]
    (root : Q) (special : I) (bad : I → Prop) (vertices : I → Finset Q)
    (head : I → Q) (tail : I → List Q)
    (hVertices : ∀ i, i = special ∨ bad i → ∀ x,
      x ∈ head i :: tail i ↔ x ≠ root ∧ x ∈ vertices i)
    (total marked : Finset Q → I → ℕ)
    (hEven : ∀ X, root ∉ X → ∀ i, Even (total X i))
    (hTotal : ∀ X, root ∉ X → ∀ i, i = special ∨ bad i →
      total X i = shoreCrossings false
        (decide (head i ∈ X) :: (tail i).map (fun x => decide (x ∈ X))))
    (hSpecial : ∀ X, root ∉ X →
      marked X special = (if head special ∈ X then 1 else 0) +
        (if shoreLast (decide (head special ∈ X))
          ((tail special).map (fun x => decide (x ∈ X))) then 1 else 0))
    (hBad : ∀ X, root ∉ X → ∀ i, i ≠ special → bad i →
      marked X i = if head i ∈ X then 1 else 0)
    (hGood : ∀ X, root ∉ X → ∀ i, i ≠ special → ¬ bad i →
      marked X i = 0 ∧ (total X i = 0 ↔ vertices i ⊆ X ∨ Disjoint (vertices i) X)) :
    HasAdmissibleAntiChain (antiChainArc root special bad vertices head tail)
      (antiChainStart root special bad vertices) (fun x => x ≠ root ∧ x ∈ vertices special) ↔
      ∀ X, root ∉ X → 2 * (∑ i, marked X i) ≤ ∑ i, total X i := by
  have hSpecialShape (X : Finset Q) (hRoot : root ∉ X) :
      (2 * marked X special ≤ total X special + 2) ∧
      (2 * marked X special = total X special + 2 ↔
        ∀ x, x ≠ root ∧ x ∈ vertices special → x ∈ X) := by
    have h := distinguished_circuit_shore_crossing_counts (decide (head special ∈ X))
      ((tail special).map (fun x => decide (x ∈ X)))
    rw [hSpecial X hRoot,hTotal X hRoot special (Or.inl rfl)]
    simp only [decide_eq_true_eq] at h
    refine ⟨h.1,h.2.trans ?_⟩
    constructor
    · intro hAll x hx
      have hm := (hVertices special (Or.inl rfl) x).mpr hx
      have hM : decide (x ∈ X) ∈ (head special :: tail special).map (fun x => decide (x ∈ X)) :=
        List.mem_map.mpr ⟨x,hm,rfl⟩
      have he := hAll (decide (x ∈ X)) hM
      exact of_decide_eq_true he
    · intro hAll t ht
      change t ∈ (head special :: tail special).map (fun x => decide (x ∈ X)) at ht
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact decide_eq_true ((hAll x ((hVertices special (Or.inl rfl) x).mp hx)))
  have hBadShape (X : Finset Q) (hRoot : root ∉ X) (i : I) (hi : i ≠ special) (hb : bad i) :
      (2 * marked X i ≤ total X i) ∧
      (2 * marked X i = total X i ↔
        ∀ x y, circuitStep x y (head i :: tail i) → y ∈ X → x ∈ X) := by
    have h := bad_circuit_shore_crossing_counts (decide (head i ∈ X))
      ((tail i).map (fun x => decide (x ∈ X)))
    rw [hBad X hRoot i hi hb,hTotal X hRoot i (Or.inr hb)]
    simp only [decide_eq_true_eq] at h
    exact ⟨h.1,eq_comm.trans (h.2.trans (shore_isChain_iff_steps (head i :: tail i) X))⟩
  refine antiChain_iff_restored_cut_inequalities _ _ _ root special
    (fun _ ha => ha.1 rfl) (fun hf => hf.1 rfl) total marked ?_
    (fun X hX => (hSpecialShape X hX).1) hEven ?_
  · intro X hX i hi
    by_cases hb : bad i
    · exact (hBadShape X hX i hi hb).1
    · rw [(hGood X hX i hi hb).1]
      exact Nat.zero_le _
  · intro X hX
    constructor
    · rintro ⟨hNoStart,hFinish,hClosed⟩
      refine ⟨(hSpecialShape X hX).2.mpr hFinish,?_⟩
      intro i hi
      by_cases hb : bad i
      · apply (hBadShape X hX i hi hb).2.mpr
        intro x y hs hy
        obtain ⟨hxM,hyM⟩ := circuitStep_mem hs
        have hx := (hVertices i (Or.inr hb) x).mp hxM
        have hy' := (hVertices i (Or.inr hb) y).mp hyM
        exact hClosed x y ⟨hx.1,hy'.1,i,hi,Or.inl ⟨hb,hs⟩⟩ hy
      · obtain ⟨hMark,hCut⟩ := hGood X hX i hi hb
        rw [hMark,mul_zero,eq_comm,hCut]
        by_cases he : ∃ y ∈ vertices i, y ∈ X
        · left
          obtain ⟨y,hy,hyX⟩ := he
          have hyRoot : y ≠ root := fun h => hX (h ▸ hyX)
          intro x hx
          have hxRoot : x ≠ root := by
            intro hEq
            subst x
            exact hNoStart y ⟨hyRoot,i,hi,hb,hx,hy⟩ hyX
          exact hClosed x y ⟨hxRoot,hyRoot,i,hi,Or.inr ⟨hb,hx,hy⟩⟩ hyX
        · right
          exact Finset.disjoint_left.mpr (fun _ h₁ h₂ => he ⟨_,h₁,h₂⟩)
    · rintro ⟨hDist,hRows⟩
      have hGoodConst (i : I) (hi : i ≠ special) (hb : ¬ bad i) :
          vertices i ⊆ X ∨ Disjoint (vertices i) X := by
        obtain ⟨hm,ht⟩ := hGood X hX i hi hb
        apply ht.mp
        have he := hRows i hi
        rw [hm,mul_zero] at he
        exact he.symm
      refine ⟨?_,(hSpecialShape X hX).2.mp hDist,?_⟩
      · intro y hy hyX
        obtain ⟨_,i,hi,hb,hr,hyV⟩ := hy
        rcases hGoodConst i hi hb with hh | hh
        · exact hX (hh hr)
        · exact (Finset.disjoint_left.mp hh) hyV hyX
      · intro x y ha hy
        obtain ⟨_,_,i,hi,⟨hb,hs⟩ | ⟨hb,hx,hyV⟩⟩ := ha
        · exact (hBadShape X hX i hi hb).2.mp (hRows i hi) x y hs hy
        · rcases hGoodConst i hi hb with hh | hh
          · exact hh hx
          · exact ((Finset.disjoint_left.mp hh) hyV hy).elim

section Quotient

open SimpleGraph ShannonColouring

variable {Q E L : Type*}

/-- The vertices incident with copies in a circuit. -/
noncomputable def circuitVertices [Fintype Q] (ends : E → Q × Q) (C : Finset E) : Finset Q :=
  univ.filter (fun v => (quotientIncidences ends C v).Nonempty)

theorem connected_copy_crossing_zero_iff [Fintype Q] (ends : E → Q × Q) (C : Finset E)
    (hConnected : ∀ v w, (quotientIncidences ends C v).Nonempty →
      (quotientIncidences ends C w).Nonempty → (quotientCopySupport ends C).Reachable v w)
    (X : Finset Q) :
    (crossingCopies ends C X).card = 0 ↔ circuitVertices ends C ⊆ X ∨ Disjoint (circuitVertices ends C) X := by
  let V := circuitVertices ends C
  have hEnds (e : E) (he : e ∈ C) : (ends e).1 ∈ V ∧ (ends e).2 ∈ V :=
    ⟨mem_filter.mpr ⟨mem_univ _,e,mem_filter.mpr ⟨he,Or.inl rfl⟩⟩,
      mem_filter.mpr ⟨mem_univ _,e,mem_filter.mpr ⟨he,Or.inr rfl⟩⟩⟩
  constructor
  · intro hZero
    have hNo : crossingCopies ends C X = ∅ := card_eq_zero.mp hZero
    have hOne (e : E) (he : e ∈ C) : (ends e).1 ∈ X ↔ (ends e).2 ∈ X := by
      by_contra hn
      have hc : CopyCrosses X (ends e) := by unfold CopyCrosses; tauto
      have hx : e ∈ crossingCopies ends C X := mem_filter.mpr ⟨he,hc⟩
      rw [hNo] at hx
      exact notMem_empty _ hx
    have hAdj (v w : Q) (h : (quotientCopySupport ends C).Adj v w) : v ∈ X ↔ w ∈ X := by
      rw [quotientCopySupport,fromEdgeSet_adj] at h
      obtain ⟨⟨e,he,hee⟩,_⟩ := h
      have ht : ends e = (v,w) ∨ ends e = (w,v) :=
        (Sym2.mk_eq_mk_iff (p := ends e) (q := (v,w))).mp hee
      rcases ht with hh | hh
      · simpa only [hh] using hOne e he
      · simpa only [hh] using (hOne e he).symm
    by_cases hh : ∃ w ∈ V, w ∈ X
    · left
      obtain ⟨w,hw,hwX⟩ := hh
      intro v hv
      have hr := hConnected v w (mem_filter.mp hv).2 (mem_filter.mp hw).2
      rw [reachable_iff_reflTransGen] at hr
      have sameSide {a b : Q} (h : Relation.ReflTransGen (quotientCopySupport ends C).Adj a b) :
          a ∈ X ↔ b ∈ X := by
        induction h with
        | refl => exact Iff.rfl
        | tail _ hEdge ih => exact ih.trans (hAdj _ _ hEdge)
      exact (sameSide hr).mpr hwX
    · right
      exact Finset.disjoint_left.mpr (fun w hw hwX => hh ⟨w,hw,hwX⟩)
  · intro h
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro e he hc
    obtain ⟨hv,hw⟩ := hEnds e he
    rcases h with h | h
    · rcases hc with hh | hh
      · exact hh.2 (h hw)
      · exact hh.2 (h hv)
    · rcases hc with hh | hh
      · exact (Finset.disjoint_left.mp h) hv hh.1
      · exact (Finset.disjoint_left.mp h) hw hh.1

theorem circuit_crossing_zero_iff [Fintype Q] (ends : E → Q × Q) (C : Finset E)
    (hC : IsQuotientCircuit ends C) (X : Finset Q) :
    (crossingCopies ends C X).card = 0 ↔ circuitVertices ends C ⊆ X ∨ Disjoint (circuitVertices ends C) X :=
  connected_copy_crossing_zero_iff ends C hC.2.2 X

/-- Fan–Zhang Lemma 5.1 for an even partition with connected blocks with the orders and
marked endpoint counts of the bad and distinguished circuits supplied. -/
theorem antiChain_iff_admissible_of_ordered_even_partition
    {I : Type*} [Fintype I] [Fintype Q] (ends : E → Q × Q) (F : Finset E) (label : Q → E → L)
    (v : Q) (e : E) (C : I → Finset E) (special : I)
    (hLoop : ∀ x ∈ F, (ends x).1 ≠ (ends x).2)
    (hC : ∀ i, C i ⊆ F)
    (hEvenC : ∀ i w, Even (quotientIncidences ends (C i) w).card)
    (hConnected : ∀ i a b, (quotientIncidences ends (C i) a).Nonempty →
      (quotientIncidences ends (C i) b).Nonempty → (quotientCopySupport ends (C i)).Reachable a b)
    (hComp : ∀ i, RespectsIncidenceClasses ends (dischargeIncidence label v e) (C i))
    (hCover : ∀ x ∈ F, ∃! i, x ∈ C i)
    (head : I → Q) (tail : I → List Q) :
    let V (i : I) := circuitVertices ends (C i)
    let bad (i : I) :=
      ((quotientIncidences ends (C i) v).filter (fun x => label v x = label v e)).Nonempty
    let m (X : Finset Q) (i : I) := (classCutCopies ends label (C i) X v (label v e)).card
    (∀ i, i = special ∨ bad i → ∀ x, x ∈ head i :: tail i ↔ x ≠ v ∧ x ∈ V i) →
    (∀ X, v ∉ X → ∀ i, i = special ∨ bad i →
      (crossingCopies ends (C i) X).card = shoreCrossings false
        (decide (head i ∈ X) :: (tail i).map (fun x => decide (x ∈ X)))) →
    (∀ X, v ∉ X → m X special = (if head special ∈ X then 1 else 0) +
      (if shoreLast (decide (head special ∈ X)) ((tail special).map (fun x => decide (x ∈ X)))
        then 1 else 0)) →
    (∀ X, v ∉ X → ∀ i, i ≠ special → bad i → m X i = if head i ∈ X then 1 else 0) →
    (HasAdmissibleAntiChain (antiChainArc v special bad V head tail) (antiChainStart v special bad V)
      (fun x => x ≠ v ∧ x ∈ V special) ↔ CutAdmissible ends label F) := by
  intro V bad m hVerts hTotal hSpecial hBad
  let total (X : Finset Q) (i : I) := (crossingCopies ends (C i) X).card
  have hEven (X : Finset Q) (_ : v ∉ X) (i : I) : Even (total X i) :=
    even_crossingCopies ends (C i) X (fun x hx => hLoop x (hC i hx)) (hEvenC i)
  have hGood (X : Finset Q) (_ : v ∉ X) (i : I) (_ : i ≠ special) (hi : ¬ bad i) :
      m X i = 0 ∧ (total X i = 0 ↔ V i ⊆ X ∨ Disjoint (V i) X) := by
    refine ⟨?_,connected_copy_crossing_zero_iff ends (C i) (hConnected i) X⟩
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro x hx hLabel
    exact hi ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,
      (mem_filter.mp hx).2⟩,hLabel⟩⟩
  rw [antiChain_iff_restored_cut_inequalities_of_circuit_orders v special bad V head tail hVerts
    total m hEven hTotal hSpecial hBad hGood]
  have hSum (X : Finset Q) := circuit_partition_cut_counts ends F label C hC
    hCover X v (label v e)
  constructor
  · intro hCuts
    apply cutAdmissible_of_discharge ends F label v e
    · exact cutAdmissible_of_even_compatible_partition ends F (dischargeIncidence label v e)
        C hC hCover hEvenC hComp hLoop
    · intro X
      by_cases hv : v ∈ X
      · obtain ⟨ht,hm⟩ := hSum Xᶜ
        have h := hCuts Xᶜ (by simpa using hv)
        change 2 * (∑ i, (classCutCopies ends label (C i) Xᶜ v (label v e)).card) ≤
          ∑ i, (crossingCopies ends (C i) Xᶜ).card at h
        rw [← ht,← hm] at h
        simpa only [classCutCopies,crossingCopies_compl] using h
      · obtain ⟨ht,hm⟩ := hSum X
        rw [ht,hm]
        exact hCuts X hv
  · intro h X hX
    obtain ⟨ht,hm⟩ := hSum X
    have hc := h X v (label v e)
    rw [ht,hm] at hc
    exact hc

/-- Fan–Zhang Lemma 5.1 for a circuit partition with the orders and
marked endpoint counts of the bad and distinguished circuits supplied. -/
theorem antiChain_iff_admissible_of_ordered_discharge
    [Fintype Q] (ends : E → Q × Q) (F : Finset E) (label : Q → E → L)
    (v : Q) (e : E) {k : ℕ} (C : Fin k → Finset E) (special : Fin k)
    (hLoop : ∀ x ∈ F, (ends x).1 ≠ (ends x).2)
    (hC : ∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧
      RespectsIncidenceClasses ends (dischargeIncidence label v e) (C i))
    (hCover : ∀ x ∈ F, ∃! i, x ∈ C i)
    (head : Fin k → Q) (tail : Fin k → List Q) :
    let V (i : Fin k) := circuitVertices ends (C i)
    let bad (i : Fin k) :=
      ((quotientIncidences ends (C i) v).filter (fun x => label v x = label v e)).Nonempty
    let m (X : Finset Q) (i : Fin k) := (classCutCopies ends label (C i) X v (label v e)).card
    (∀ i, i = special ∨ bad i → ∀ x, x ∈ head i :: tail i ↔ x ≠ v ∧ x ∈ V i) →
    (∀ X, v ∉ X → ∀ i, i = special ∨ bad i →
      (crossingCopies ends (C i) X).card = shoreCrossings false
        (decide (head i ∈ X) :: (tail i).map (fun x => decide (x ∈ X)))) →
    (∀ X, v ∉ X → m X special = (if head special ∈ X then 1 else 0) +
      (if shoreLast (decide (head special ∈ X)) ((tail special).map (fun x => decide (x ∈ X)))
        then 1 else 0)) →
    (∀ X, v ∉ X → ∀ i, i ≠ special → bad i → m X i = if head i ∈ X then 1 else 0) →
    (HasAdmissibleAntiChain (antiChainArc v special bad V head tail) (antiChainStart v special bad V)
      (fun x => x ≠ v ∧ x ∈ V special) ↔ CutAdmissible ends label F) :=
  antiChain_iff_admissible_of_ordered_even_partition ends F label v e C special hLoop
    (fun i => (hC i).1) (fun i w => (hC i).2.1.evenIncidences w)
    (fun i => (hC i).2.1.2.2) (fun i => (hC i).2.2) hCover head tail

end Quotient

end OverfullWork.ChenShan
