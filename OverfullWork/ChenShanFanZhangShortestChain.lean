module

public import OverfullWork.ChenShanFanZhangCircuitOrder
public import Mathlib.Combinatorics.Quiver.Path.Vertices

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

inductive AntiChainNode (Q : Type*)
  | source
  | interior (x : Q)
  | sink

section TaggedChain

variable {Q E I L : Type*} [Fintype Q]
variable {ends : E → Q × Q} {label : Q → E → L}
variable {v : Q} {e : E} {C : I → Finset E} {special : I}

open AntiChainNode

/-- Split the root into the initial and terminal node. Each arrow
retains the index of the block that supplies it. -/
def OrderedDischarge.taggedStep (R : OrderedDischarge ends label v e C special) (i : I) :
    AntiChainNode Q → AntiChainNode Q → Prop
  | .source, .interior x => R.startFrom i x
  | .interior x, .interior y => R.arcFrom i x y
  | .interior x, .sink => i = special ∧ R.finish x
  | _, _ => False

def OrderedDischarge.chainQuiver (R : OrderedDischarge ends label v e C special) : Quiver (AntiChainNode Q) :=
  ⟨fun x y => {i : I // R.taggedStep i x y}⟩

abbrev OrderedDischarge.Chain (R : OrderedDischarge ends label v e C special) :=
  @Quiver.Path (AntiChainNode Q) R.chainQuiver source sink

theorem OrderedDischarge.nonempty_chain_of_admissible (R : OrderedDischarge ends label v e C special)
    (h : HasAdmissibleAntiChain R.arc R.start R.finish) : Nonempty R.Chain := by
  letI := R.chainQuiver
  obtain ⟨x,y,hStart,hReach,hFinish⟩ := h
  obtain ⟨i,hi⟩ := (R.start_iff_exists_from x).mp hStart
  have hInitial : Nonempty (Quiver.Path source (interior x)) :=
    ⟨Quiver.Path.nil.cons ⟨i,hi⟩⟩
  have hInterior : Nonempty (Quiver.Path source (interior y)) := by
    clear hFinish
    induction hReach with
    | refl => exact hInitial
    | tail _ hStep ih =>
      obtain ⟨p⟩ := ih
      obtain ⟨j,hj⟩ := (R.arc_iff_exists_from _ _).mp hStep
      exact ⟨p.cons ⟨j,hj⟩⟩
  obtain ⟨p⟩ := hInterior
  exact ⟨p.cons ⟨special,rfl,hFinish⟩⟩

theorem OrderedDischarge.exists_shortest_chain (R : OrderedDischarge ends label v e C special)
    (h : HasAdmissibleAntiChain R.arc R.start R.finish) :
    letI := R.chainQuiver
    ∃ p : R.Chain, ∀ q : R.Chain, p.length ≤ q.length := by
  letI := R.chainQuiver
  obtain ⟨p⟩ := R.nonempty_chain_of_admissible h
  have hex : ∃ n, ∃ q : R.Chain, q.length = n := ⟨p.length,p,rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec hex
  exact ⟨q,fun r => hq.symm ▸ Nat.find_min' hex ⟨r,rfl⟩⟩

end TaggedChain

private theorem shortest_chain_segment_le {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (hShortest : ∀ q : Quiver.Path a b, p.length ≤ q.length)
    (s t : ℕ) (hs : s ≤ p.length) (ht : t ≤ p.length)
    (q : Quiver.Path (p.vertices[s]'(by rw [Quiver.Path.vertices_length]; omega))
      (p.vertices[t]'(by rw [Quiver.Path.vertices_length]; omega))) :
    t ≤ s + q.length := by
  have hS : s < p.vertices.length := by rw [Quiver.Path.vertices_length]; omega
  have hT : t < p.vertices.length := by rw [Quiver.Path.vertices_length]; omega
  obtain ⟨x,p₁,p₂,hp,hLen,rfl⟩ := p.exists_eq_comp_and_length_eq_of_lt_length s hS
  obtain ⟨y,p₃,p₄,hp',hLen',rfl⟩ := p.exists_eq_comp_and_length_eq_of_lt_length t hT
  have hb := hShortest ((p₁.comp q).comp p₄)
  have hc := congrArg Quiver.Path.length hp'
  simp only [Quiver.Path.length_comp] at hb hc
  omega

private theorem shortest_chain_no_repeat {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (hShortest : ∀ q : Quiver.Path a b, p.length ≤ q.length) :
    p.vertices.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j hij
  have hli : i.val ≤ p.length := Nat.le_of_lt_succ (i.isLt.trans_eq (Quiver.Path.vertices_length p))
  have hlj : j.val ≤ p.length := Nat.le_of_lt_succ (j.isLt.trans_eq (Quiver.Path.vertices_length p))
  have hZero (x y : V) (hxy : x = y) : ∃ q : Quiver.Path x y, q.length = 0 := by
    subst y
    exact ⟨.nil,rfl⟩
  obtain ⟨qi,hqi⟩ := hZero _ _ hij
  obtain ⟨qj,hqj⟩ := hZero _ _ hij.symm
  have h₁ := shortest_chain_segment_le p hShortest i.val j.val hli hlj qi
  have h₂ := shortest_chain_segment_le p hShortest j.val i.val hlj hli qj
  apply Fin.ext
  omega

section StepPositions

variable {Q E I L : Type*} [Fintype Q]
variable {ends : E → Q × Q} {label : Q → E → L}
variable {v : Q} {e : E} {C : I → Finset E} {special : I}
variable (R : OrderedDischarge ends label v e C special)

abbrev OrderedDischarge.Path (a b : AntiChainNode Q) := @Quiver.Path _ R.chainQuiver a b

/-- The inducing indices of the arrows, in path order. -/
def OrderedDischarge.tags {a b : AntiChainNode Q} (p : R.Path a b) : List I := by
  letI := R.chainQuiver
  induction p with
  | nil => exact []
  | cons p h ih => exact ih ++ [h.val]

theorem OrderedDischarge.tags_cons {a b c : AntiChainNode Q} (p : R.Path a b)
    (h : {i : I // R.taggedStep i b c}) :
    letI := R.chainQuiver
    R.tags (p.cons h) = R.tags p ++ [h.val] := rfl

theorem OrderedDischarge.tags_length {a b : AntiChainNode Q} (p : R.Path a b) :
    letI := R.chainQuiver
    (R.tags p).length = p.length := by
  letI := R.chainQuiver
  induction p with
  | nil => rfl
  | cons p h ih =>
    change (R.tags p ++ [h.val]).length = p.length + 1
    rw [List.length_append,ih]
    rfl

private theorem vertices_getElem_last {V : Type*} [Quiver V] {a b : V} (p : Quiver.Path a b) :
    p.vertices[p.length]'(by simp) = b := by
  have h := p.vertices_getLast
  rw [List.getLast_eq_getElem] at h
  simpa using h

theorem OrderedDischarge.taggedStep_at {a b : AntiChainNode Q} (p : R.Path a b) :
    letI := R.chainQuiver
    ∀ (j : ℕ) (hj : j < p.length),
      R.taggedStep ((R.tags p)[j]'(by rw [R.tags_length]; exact hj))
        (p.vertices[j]'(by rw [Quiver.Path.vertices_length]; omega))
        (p.vertices[j+1]'(by rw [Quiver.Path.vertices_length]; omega)) := by
  letI := R.chainQuiver
  intro j hj
  induction p with
  | nil => exact (Nat.not_lt_zero _ hj).elim
  | @cons b c p h ih =>
    simp only [Quiver.Path.length_cons] at hj
    have hTag : (R.tags p).length = p.length := R.tags_length p
    have hVert : p.vertices.length = p.length + 1 := Quiver.Path.vertices_length p
    change R.taggedStep ((R.tags p ++ [h.val])[j]'(by rw [List.length_append,hTag]; exact hj))
      ((p.cons h).vertices[j]'(by simp; omega))
      ((p.cons h).vertices[j+1]'(by simp; omega))
    by_cases hh : j < p.length
    · have h₀ : j < (R.tags p).length := by omega
      have h₁ : j < p.vertices.length := by omega
      have h₂ : j+1 < p.vertices.length := by omega
      simpa only [Quiver.Path.vertices_cons,List.concat_eq_append,
        List.getElem_append_left h₀,List.getElem_append_left h₁,List.getElem_append_left h₂] using ih hh
    · have he : j = p.length := by omega
      subst j
      have h₀ : (R.tags p).length ≤ p.length := hTag.le
      have h₁ : p.length < p.vertices.length := by omega
      have h₂ : p.vertices.length ≤ p.length+1 := hVert.le
      simpa only [Quiver.Path.vertices_cons,List.concat_eq_append,
        List.getElem_append_right h₀,List.getElem_append_left h₁,List.getElem_append_right h₂,hTag,hVert,
        Nat.sub_self,List.getElem_cons_zero,vertices_getElem_last p] using h.property

/-- A good block in the shortcut argument excludes the distinguished
block and avoids the restored class. -/
def OrderedDischarge.ordinaryGood (_R : OrderedDischarge ends label v e C special) (i : I) : Prop :=
  i ≠ special ∧ ¬ meetsRestoredClass ends label v e (C i)

def OrderedDischarge.blockNode (_R : OrderedDischarge ends label v e C special) (i : I) :
    AntiChainNode Q → Prop
  | .source => v ∈ circuitVertices ends (C i)
  | .interior x => x ≠ v ∧ x ∈ circuitVertices ends (C i)
  | .sink => False

theorem OrderedDischarge.good_step_nodes (i : I) (hi : R.ordinaryGood i)
    {a b : AntiChainNode Q} (h : R.taggedStep i a b) :
    R.blockNode i a ∧ ∃ x : Q, b = .interior x ∧ R.blockNode i b := by
  cases a <;> cases b <;>
    simp_all [OrderedDischarge.taggedStep,OrderedDischarge.ordinaryGood,OrderedDischarge.startFrom,
      OrderedDischarge.arcFrom,OrderedDischarge.blockNode]

theorem OrderedDischarge.good_step_of_nodes (i : I) (hi : R.ordinaryGood i)
    {a : AntiChainNode Q} {b : Q} (ha : R.blockNode i a) (hb : R.blockNode i (.interior b)) :
    R.taggedStep i a (.interior b) := by
  cases a
  · exact ⟨hb.1,hi.1,hi.2,ha,hb.2⟩
  · exact ⟨ha.1,hb.1,hi.1,Or.inr ⟨hi.2,ha.2,hb.2⟩⟩
  · exact ha.elim

private def OrderedDischarge.singleStep (i : I) {a b : AntiChainNode Q}
    (h : R.taggedStep i a b) : R.Path a b :=
  @Quiver.Path.cons _ R.chainQuiver a a b (@Quiver.Path.nil _ R.chainQuiver a) ⟨i,h⟩

/-- A chain vertex in a good block used by the shortest chain is one
of the two endpoints of that step. The source is treated separately. -/
theorem OrderedDischarge.shortest_good_step_contains_only_ends (p : R.Chain) :
    letI := R.chainQuiver
    ∀ (hShortest : ∀ q : R.Chain, p.length ≤ q.length)
      (j : ℕ) (hj : j < p.length) (t : ℕ) (ht : t ≤ p.length)
      (i : I) (x : Q),
      R.ordinaryGood i →
      R.taggedStep i (p.vertices[j]'(by simp; omega)) (p.vertices[j+1]'(by simp; omega)) →
      p.vertices[t]'(by simp; omega) = .interior x →
      R.blockNode i (.interior x) → t = j ∨ t = j+1 := by
  letI := R.chainQuiver
  intro hShortest j hj t ht i x hi hStep hAt hx
  obtain ⟨hFirst,y,hy,hEnd⟩ := R.good_step_nodes i hi hStep
  by_cases hBefore : t < j
  · have htV : R.blockNode i (p.vertices[t]'(by simp; omega)) := hAt.symm ▸ hx
    have hMove : R.taggedStep i (p.vertices[t]'(by simp; omega))
        (p.vertices[j+1]'(by simp; omega)) := by
      rw [hy]
      exact R.good_step_of_nodes i hi htV (hy ▸ hEnd)
    have h := shortest_chain_segment_le p hShortest t (j+1) ht (by omega)
      (R.singleStep i hMove)
    dsimp [OrderedDischarge.singleStep,Quiver.Path.length] at h
    omega
  by_cases hAfter : j+1 < t
  · have hMove : R.taggedStep i (p.vertices[j]'(by simp; omega))
        (p.vertices[t]'(by simp; omega)) := by
      rw [hAt]
      exact R.good_step_of_nodes i hi hFirst hx
    have h := shortest_chain_segment_le p hShortest j t (by omega) ht
      (R.singleStep i hMove)
    dsimp [OrderedDischarge.singleStep,Quiver.Path.length] at h
    omega
  omega

/-- Two good steps with a common nonroot vertex are at most one
position apart in a shortest chain. Otherwise the two arrows through
the common vertex shorten the segment between the steps. -/
theorem OrderedDischarge.shortest_good_steps_intersect_only_adjacent (p : R.Chain) :
    letI := R.chainQuiver
    ∀ (hShortest : ∀ q : R.Chain, p.length ≤ q.length)
      (j : ℕ) (hj : j < p.length) (t : ℕ) (ht : t < p.length) (i l : I) (x : Q),
      R.ordinaryGood i → R.ordinaryGood l →
      R.taggedStep i (p.vertices[j]'(by simp; omega)) (p.vertices[j+1]'(by simp; omega)) →
      R.taggedStep l (p.vertices[t]'(by simp; omega)) (p.vertices[t+1]'(by simp; omega)) →
      R.blockNode i (.interior x) → R.blockNode l (.interior x) →
      t ≤ j+1 := by
  letI := R.chainQuiver
  intro hShortest j hj t ht i l x hi hl hFirst hEnd hxi hxl
  obtain ⟨hs,_,_,_⟩ := R.good_step_nodes i hi hFirst
  obtain ⟨_,y,hy,hb⟩ := R.good_step_nodes l hl hEnd
  have hIn := R.good_step_of_nodes i hi hs hxi
  have hOut : R.taggedStep l (.interior x) (p.vertices[t+1]'(by simp; omega)) := by
    rw [hy]
    exact R.good_step_of_nodes l hl hxl (hy ▸ hb)
  have h := shortest_chain_segment_le p hShortest j (t+1) (by omega) (by omega)
    ((R.singleStep i hIn).comp (R.singleStep l hOut))
  change t+1 ≤ j + 2 at h
  omega

/-- A good block supplies at most one step of a shortest chain. -/
theorem OrderedDischarge.shortest_good_block_used_once (p : R.Chain) :
    letI := R.chainQuiver
    ∀ (hShortest : ∀ q : R.Chain, p.length ≤ q.length)
      (j : ℕ) (hj : j < p.length) (t : ℕ) (ht : t < p.length) (i : I),
      R.ordinaryGood i →
      R.taggedStep i (p.vertices[j]'(by simp; omega)) (p.vertices[j+1]'(by simp; omega)) →
      R.taggedStep i (p.vertices[t]'(by simp; omega)) (p.vertices[t+1]'(by simp; omega)) → j = t := by
  letI := R.chainQuiver
  intro hShortest j hj t ht i hi hjStep htStep
  obtain ⟨jIn,x,hx,jOut⟩ := R.good_step_nodes i hi hjStep
  obtain ⟨tIn,y,hy,tOut⟩ := R.good_step_nodes i hi htStep
  have hOne : R.taggedStep i (p.vertices[j]'(by simp; omega))
      (p.vertices[t+1]'(by simp; omega)) := by
    rw [hy]
    exact R.good_step_of_nodes i hi jIn (hy ▸ tOut)
  have hTwo : R.taggedStep i (p.vertices[t]'(by simp; omega))
      (p.vertices[j+1]'(by simp; omega)) := by
    rw [hx]
    exact R.good_step_of_nodes i hi tIn (hx ▸ jOut)
  have h₁ := shortest_chain_segment_le p hShortest j (t+1) (by omega) (by omega)
    (R.singleStep i hOne)
  have h₂ := shortest_chain_segment_le p hShortest t (j+1) (by omega) (by omega)
    (R.singleStep i hTwo)
  change t+1 ≤ j+1 at h₁
  change j+1 ≤ t+1 at h₂
  omega

theorem OrderedDischarge.shortest_good_step_through_root_is_first (p : R.Chain) :
    letI := R.chainQuiver
    ∀ (_hShortest : ∀ q : R.Chain, p.length ≤ q.length) (j : ℕ) (hj : j < p.length) (i : I),
      R.ordinaryGood i →
      R.taggedStep i (p.vertices[j]'(by simp; omega)) (p.vertices[j+1]'(by simp; omega)) →
      R.blockNode i .source → j = 0 := by
  letI := R.chainQuiver
  intro hShortest j hj i hi hStep hRoot
  obtain ⟨_,x,hx,hBound⟩ := R.good_step_nodes i hi hStep
  have hm : R.taggedStep i (p.vertices[0]'(by simp)) (p.vertices[j+1]'(by simp; omega)) := by
    rw [Quiver.Path.getElem_vertices_zero,hx]
    exact R.good_step_of_nodes i hi hRoot (hx ▸ hBound)
  have h := shortest_chain_segment_le p hShortest 0 (j+1) (by omega) (by omega)
    (R.singleStep i hm)
  change j+1 ≤ 0+1 at h
  omega

theorem OrderedDischarge.shortest_good_step_meeting_finish_is_penultimate (p : R.Chain) :
    letI := R.chainQuiver
    ∀ (_hShortest : ∀ q : R.Chain, p.length ≤ q.length) (j : ℕ) (hj : j < p.length) (i : I) (x : Q),
      R.ordinaryGood i →
      R.taggedStep i (p.vertices[j]'(by simp; omega)) (p.vertices[j+1]'(by simp; omega)) →
      R.blockNode i (.interior x) → R.finish x → p.length = j+2 := by
  letI := R.chainQuiver
  intro hShortest j hj i x hi hStep hx hf
  obtain ⟨hStart,y,hy,_⟩ := R.good_step_nodes i hi hStep
  have hTo := R.good_step_of_nodes i hi hStart hx
  have hLast : R.taggedStep special (.interior x) (p.vertices[p.length]'(by simp)) := by
    rw [vertices_getElem_last]
    exact ⟨rfl,hf⟩
  have h := shortest_chain_segment_le p hShortest j p.length (by omega) (by omega)
    ((R.singleStep i hTo).comp (R.singleStep special hLast))
  change p.length ≤ j+2 at h
  have hNe : j+1 ≠ p.length := by
    intro he
    have hs : p.vertices[j+1]'(by simp; omega) = .sink := by
      simp only [he,vertices_getElem_last]
    have hh := hs.symm.trans hy
    cases hh
  omega

theorem OrderedDischarge.shortest_chain_vertices_nodup (p : R.Chain) :
    letI := R.chainQuiver
    (∀ q : R.Chain, p.length ≤ q.length) → p.vertices.Nodup := by
  letI := R.chainQuiver
  exact shortest_chain_no_repeat p

private theorem OrderedDischarge.path_avoiding_semantics
    (keep : I → Prop) {t : AntiChainNode Q} (p : R.Path .source t) (hTags : ∀ j ∈ R.tags p, keep j) :
    match t with
    | .source => True
    | .interior y => ∃ x, (∃ i, keep i ∧ R.startFrom i x) ∧
        Relation.ReflTransGen (fun a b => ∃ i, keep i ∧ R.arcFrom i a b) x y
    | .sink => HasAdmissibleAntiChain (fun a b => ∃ i, keep i ∧ R.arcFrom i a b)
        (fun a => ∃ i, keep i ∧ R.startFrom i a) R.finish := by
  letI := R.chainQuiver
  induction p with
  | nil => trivial
  | @cons b c p step ih =>
    have hTags' : ∀ j ∈ R.tags p ++ [step.val], keep j := hTags
    have hKeep := hTags' _ (List.mem_append_right _ (List.mem_singleton_self _))
    have hp := ih (fun j hj => hTags' j (List.mem_append_left _ hj))
    have hStep : R.taggedStep step.val b c := step.property
    cases b <;> cases c <;> try exact hStep.elim
    · exact ⟨_,⟨step.val,hKeep,hStep⟩,.refl⟩
    · obtain ⟨x,hx,hPath⟩ := hp
      exact ⟨x,hx,hPath.tail ⟨step.val,hKeep,hStep⟩⟩
    · obtain ⟨x,hx,hPath⟩ := hp
      exact ⟨x,_,hx,hPath,hStep.2⟩

/-- Attach the deletion argument of Lemma 6.1 to the actual list
of inducing indices in a chain. -/
theorem OrderedDischarge.mem_tags_of_minimal_counterexample
    [Fintype I] {label' : Q → E → E} {F : Finset E}
    (R' : OrderedDischarge ends label' v e C special) (p : R'.Chain)
    (h : IsMinimalIncidenceCounterexample ends F label')
    (hLoop : ∀ x ∈ F, (ends x).1 ≠ (ends x).2)
    (hC : ∀ i, C i ⊆ F)
    (hEven : ∀ i w, Even (quotientIncidences ends (C i) w).card)
    (hConnected : ∀ i a b, (quotientIncidences ends (C i) a).Nonempty →
      (quotientIncidences ends (C i) b).Nonempty → (quotientCopySupport ends (C i)).Reachable a b)
    (hComp : ∀ i, RespectsIncidenceClasses ends (dischargeIncidence label' v e) (C i))
    (hCover : ∀ x ∈ F, ∃! i, x ∈ C i)
    (hCircuits : ∀ i, i = special ∨ meetsRestoredClass ends label' v e (C i) → IsQuotientCircuit ends (C i))
    (j : I) (hj : special ≠ j) (hNon : (C j).Nonempty)
    (hOrdinary : RespectsIncidenceClasses ends label' (C j)) :
    j ∈ R'.tags p := by
  by_contra hn
  exact h.no_antiChain_after_erase R' hLoop hC hEven hConnected hComp hCover hCircuits j hj hNon hOrdinary
    (R'.path_avoiding_semantics (fun i => i ≠ j) p (fun i hi he => hn (he ▸ hi)))

/-- The counting conclusion of Fan–Zhang Lemma 6.2. It includes the
distinguished block, whose terminal step is supplied separately.
The use hypothesis for the ordinary good blocks follows from
`mem_tags_of_minimal_counterexample`. -/
theorem OrderedDischarge.shortest_chain_good_block_count_le_two [Fintype I] (p : R.Chain) :
    letI := R.chainQuiver
    ∀ (_hShortest : ∀ q : R.Chain, p.length ≤ q.length)
      (_hUse : ∀ i, R.ordinaryGood i → i ∈ R.tags p) (x : Q),
      ((univ : Finset I).filter (fun i =>
        (i = special ∨ R.ordinaryGood i) ∧ x ∈ circuitVertices ends (C i))).card ≤ 2 := by
  letI := R.chainQuiver
  intro hShortest hUse x
  let S := (univ : Finset I).filter (fun i =>
    (i = special ∨ R.ordinaryGood i) ∧ x ∈ circuitVertices ends (C i))
  have hPosition (i : I) (hi : R.ordinaryGood i) :
      ∃ n, ∃ hn : n < (R.tags p).length, (R.tags p)[n] = i :=
    List.mem_iff_getElem.mp (hUse i hi)
  choose pos hLen hTag using hPosition
  have hLen' (i : I) (hi : R.ordinaryGood i) : pos i hi < p.length :=
    (hLen i hi).trans_eq (R.tags_length p)
  have hStep (i : I) (hi : R.ordinaryGood i) :
      R.taggedStep i (p.vertices[pos i hi]'(by simp; have := hLen' i hi; omega))
        (p.vertices[pos i hi + 1]'(by simp; have := hLen' i hi; omega)) := by
    have hs := R.taggedStep_at p (pos i hi) (hLen' i hi)
    rw [hTag i hi] at hs
    exact hs
  have hDistinct (a b : I) (ha : R.ordinaryGood a) (hb : R.ordinaryGood b) (hne : a ≠ b) :
      pos a ha ≠ pos b hb := by
    intro he
    have h₁ := hTag a ha
    have h₂ := hTag b hb
    have hs : (R.tags p)[pos a ha]'(hLen a ha) = (R.tags p)[pos b hb]'(hLen b hb) := by
      simp only [he]
    exact hne (h₁.symm.trans (hs.trans h₂))
  have hNear (a b : I) (ha : R.ordinaryGood a) (hb : R.ordinaryGood b)
      (hxa : x ∈ circuitVertices ends (C a)) (hxb : x ∈ circuitVertices ends (C b)) :
      pos b hb ≤ pos a ha + 1 := by
    by_cases hRoot : x = v
    · subst x
      have h₁ := R.shortest_good_step_through_root_is_first p hShortest (pos a ha)
        (hLen' a ha) a ha (hStep a ha) hxa
      have h₂ := R.shortest_good_step_through_root_is_first p hShortest (pos b hb)
        (hLen' b hb) b hb (hStep b hb) hxb
      omega
    · exact R.shortest_good_steps_intersect_only_adjacent p hShortest (pos a ha) (hLen' a ha)
        (pos b hb) (hLen' b hb) a b x ha hb (hStep a ha) (hStep b hb) ⟨hRoot,hxa⟩ ⟨hRoot,hxb⟩
  have hAtSpecial (hxs : x ∈ circuitVertices ends (C special)) (a b : I)
      (ha : R.ordinaryGood a) (hb : R.ordinaryGood b)
      (hxa : x ∈ circuitVertices ends (C a)) (hxb : x ∈ circuitVertices ends (C b)) :
      a = b := by
    by_contra hne
    have hd := hDistinct a b ha hb hne
    by_cases hRoot : x = v
    · subst x
      have h₁ := R.shortest_good_step_through_root_is_first p hShortest (pos a ha)
        (hLen' a ha) a ha (hStep a ha) hxa
      have h₂ := R.shortest_good_step_through_root_is_first p hShortest (pos b hb)
        (hLen' b hb) b hb (hStep b hb) hxb
      omega
    · have h₁ := R.shortest_good_step_meeting_finish_is_penultimate p hShortest (pos a ha)
        (hLen' a ha) a x ha (hStep a ha) ⟨hRoot,hxa⟩ ⟨hRoot,hxs⟩
      have h₂ := R.shortest_good_step_meeting_finish_is_penultimate p hShortest (pos b hb)
        (hLen' b hb) b x hb (hStep b hb) ⟨hRoot,hxb⟩ ⟨hRoot,hxs⟩
      omega
  change S.card ≤ 2
  by_contra hn
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp (Nat.lt_of_not_ge hn)
  obtain ⟨hA,hxa⟩ := (mem_filter.mp ha).2
  obtain ⟨hB,hxb⟩ := (mem_filter.mp hb).2
  obtain ⟨hC,hxc⟩ := (mem_filter.mp hc).2
  rcases hA with rfl | hA
  · exact hbc (hAtSpecial hxa b c (hB.resolve_left hab.symm) (hC.resolve_left hac.symm) hxb hxc)
  rcases hB with rfl | hB
  · exact hac (hAtSpecial hxb a c hA (hC.resolve_left hbc.symm) hxa hxc)
  rcases hC with rfl | hC
  · exact hab (hAtSpecial hxc a b hA hB hxa hxb)
  have hAB := hDistinct a b hA hB hab
  have hAC := hDistinct a c hA hC hac
  have hBC := hDistinct b c hB hC hbc
  have h₁ := hNear a b hA hB hxa hxb
  have h₂ := hNear b a hB hA hxb hxa
  have h₃ := hNear a c hA hC hxa hxc
  have h₄ := hNear c a hC hA hxc hxa
  have h₅ := hNear b c hB hC hxb hxc
  have h₆ := hNear c b hC hB hxc hxb
  omega

end StepPositions

/-- The degree bound of Fan–Zhang Lemma 6.3, obtained from the
two good blocks and the r - 2 blocks meeting the restored class once. -/
theorem IsMinimalIncidenceCounterexample.degree_le_twice_restored_class
    {Q E : Type*} [Fintype Q] {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (v : Q) (x y : E) (hx : x ∈ quotientIncidences ends F v)
    (hy : y ∈ quotientIncidences ends F v) (hne : x ≠ y) (hEq : label v x = label v y) :
    ∀ w, (quotientIncidences ends F w).card ≤
      2 * ((quotientIncidences ends F v).filter (fun e => label v e = label v x)).card := by
  let T := (quotientIncidences ends F v).filter (fun e => label v e = label v x)
  obtain ⟨k,C,i,hC,hCover,hX,hTwo,hOrd,hCount,_⟩ := h.discharge_circuit_counts hLoop v x y hx hy hne hEq
  have hSub (j : Fin k) : T ∩ C j ⊆ quotientIncidences ends (C j) v := by
    intro z hz
    obtain ⟨hzT,hzC⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨hzC,(mem_filter.mp (mem_filter.mp hzT).1).2⟩
  have hFull : T ∩ C i = quotientIncidences ends (C i) v := by
    have hNon : (quotientIncidences ends (C i) v).Nonempty := ⟨x,hSub i hX⟩
    apply eq_of_subset_of_card_le (hSub i)
    rw [(hC i).2.1.2.1 v hNon,hTwo]
  have hMarked (z : E) (hz : z ∈ quotientIncidences ends (C i) v) : label v z = label v x := by
    have hz' : z ∈ T ∩ C i := hFull.symm ▸ hz
    exact (mem_filter.mp (mem_inter.mp hz').1).2
  have hMarkedCircuit (j : Fin k)
      (_ : j = i ∨ meetsRestoredClass ends label v x (C j)) : IsQuotientCircuit ends (C j) :=
    (hC j).2.1
  have hSubF (j : Fin k) : C j ⊆ F := (hC j).1
  have hEven (j : Fin k) := (hC j).2.1.evenIncidences
  have hConn (j : Fin k) := (hC j).2.1.2.2
  have hComp (j : Fin k) := (hC j).2.2
  obtain ⟨R⟩ := exists_ordered_discharge hMarkedCircuit (fun j z hz => hLoop z (hSubF j hz))
    (hSub i hX) hMarked hOrd
  have hChain := (R.antiChain_iff_admissible F hLoop hSubF hEven hConn hComp hCover hMarkedCircuit).mpr h.2.1
  obtain ⟨p,hShortest⟩ := R.exists_shortest_chain hChain
  have hUse (j : Fin k) (hj : R.ordinaryGood j) : j ∈ R.tags p :=
    R.mem_tags_of_minimal_counterexample p h hLoop hSubF hEven hConn hComp hCover hMarkedCircuit
      j hj.1.symm (hC j).2.1.1 (hOrd j hj.1)
  intro w
  let A := (univ : Finset (Fin k)).filter (fun j => w ∈ circuitVertices ends (C j))
  let G := (univ : Finset (Fin k)).filter (fun j =>
    (j = i ∨ R.ordinaryGood j) ∧ w ∈ circuitVertices ends (C j))
  let B := (univ : Finset (Fin k)).filter (fun j => (T ∩ C j).card = 1)
  have hG : G.card ≤ 2 := by
    convert R.shortest_chain_good_block_count_le_two p hShortest hUse w using 2
    unfold G
    congr
  have hB : B.card + 2 = T.card := hCount
  have hAGB : A ⊆ G ∪ B := by
    intro j hj
    have hjV := (mem_filter.mp hj).2
    by_cases hjS : j = i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Or.inl hjS,hjV⟩)
    by_cases hjBad : meetsRestoredClass ends label v x (C j)
    · apply mem_union_right
      obtain ⟨z,hz⟩ := hjBad
      obtain ⟨hzC,hzL⟩ := mem_filter.mp hz
      obtain ⟨hzSub,hzV⟩ := mem_filter.mp hzC
      have hzT : z ∈ T := mem_filter.mpr ⟨mem_filter.mpr ⟨hSubF j hzSub,hzV⟩,hzL⟩
      have hp : 0 < (T ∩ C j).card := card_pos.mpr ⟨z,mem_inter.mpr ⟨hzT,hzSub⟩⟩
      have hLe : (T ∩ C j).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        have haL := (mem_filter.mp (mem_inter.mp ha).1).2
        have hbL := (mem_filter.mp (mem_inter.mp hb).1).2
        exact (hOrd j hjS) v a b (hSub j ha) (hSub j hb) (haL.trans hbL.symm)
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨hjS,hjBad⟩,hjV⟩)
  have hA := (card_le_card hAGB).trans (card_union_le G B)
  have hTotal := (circuit_partition_cut_counts ends F label C hSubF hCover {w} w (label v x)).1
  have hInc (j : Fin k) : crossingCopies ends (C j) {w} = quotientIncidences ends (C j) w :=
    crossingCopies_singleton_eq_incident ends (C j) w (fun z hz => hLoop z (hSubF j hz))
  rw [crossingCopies_singleton_eq_incident ends F w hLoop] at hTotal
  simp only [hInc] at hTotal
  have hD : (quotientIncidences ends F w).card = 2 * A.card := by
    rw [hTotal]
    calc
      _ = ∑ j, if w ∈ circuitVertices ends (C j) then 2 else 0 := by
        apply sum_congr rfl
        intro j _
        split
        · rename_i hh
          exact (hC j).2.1.2.1 w (mem_filter.mp hh).2
        · rename_i hn
          have hN : ¬ (quotientIncidences ends (C j) w).Nonempty :=
            fun hw => hn (mem_filter.mpr ⟨mem_univ _,hw⟩)
          rw [not_nonempty_iff_eq_empty.mp hN,card_empty]
      _ = 2 * A.card := by rw [← sum_filter]; simp [A,Nat.mul_comm]
  change (quotientIncidences ends F w).card ≤ 2 * T.card
  omega

theorem IsMinimalIncidenceCounterexample.degree_le_twice_nontrivial_class
    {Q E : Type*} [Fintype Q] {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (v : Q) (r : E)
    (hr : 2 ≤ ((quotientIncidences ends F v).filter (fun e => label v e = r)).card) :
    ∀ w, (quotientIncidences ends F w).card ≤
      2 * ((quotientIncidences ends F v).filter (fun e => label v e = r)).card := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < _ from hr)
  obtain ⟨hxi,hxr⟩ := mem_filter.mp hx
  obtain ⟨hyi,hyr⟩ := mem_filter.mp hy
  intro w
  simpa only [hxr] using h.degree_le_twice_restored_class hLoop v x y hxi hyi hne (hxr.trans hyr.symm) w

private theorem incidence_class_le_half_of_admissible
    {Q E : Type*} {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : CutAdmissible ends label F)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) (v : Q) (r : E) :
    2 * ((quotientIncidences ends F v).filter (fun e => label v e = r)).card ≤
      (quotientIncidences ends F v).card := by
  have hCut := h {v} v r
  unfold classCutCopies at hCut
  rw [crossingCopies_singleton_eq_incident ends F v hLoop] at hCut
  have hSelf : quotientIncidences ends (quotientIncidences ends F v) v = quotientIncidences ends F v :=
    filter_eq_self.mpr (fun _ hx => (mem_filter.mp hx).2)
  simpa only [hSelf] using hCut

/-- A nontrivial class saturates its vertex: the degree bound and
the singleton cut inequality give equality. -/
theorem IsMinimalIncidenceCounterexample.degree_eq_twice_nontrivial_class
    {Q E : Type*} [Fintype Q] {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) (v : Q) (r : E)
    (hr : 2 ≤ ((quotientIncidences ends F v).filter (fun e => label v e = r)).card) :
    (quotientIncidences ends F v).card =
      2 * ((quotientIncidences ends F v).filter (fun e => label v e = r)).card :=
  Nat.le_antisymm (h.degree_le_twice_nontrivial_class hLoop v r hr v)
    (incidence_class_le_half_of_admissible h.2.1 hLoop v r)

/-- Every nontrivial incidence class of a minimal counterexample has
the same size. This is the second part of Fan–Zhang Lemma 6.3. -/
theorem IsMinimalIncidenceCounterexample.nontrivial_class_sizes_equal
    {Q E : Type*} [Fintype Q] {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) (v w : Q) (r s : E)
    (hr : 2 ≤ ((quotientIncidences ends F v).filter (fun e => label v e = r)).card)
    (hs : 2 ≤ ((quotientIncidences ends F w).filter (fun e => label w e = s)).card) :
    ((quotientIncidences ends F v).filter (fun e => label v e = r)).card =
      ((quotientIncidences ends F w).filter (fun e => label w e = s)).card := by
  have h₁ := h.degree_le_twice_nontrivial_class hLoop v r hr w
  have h₂ := h.degree_le_twice_nontrivial_class hLoop w s hs v
  have h₃ := incidence_class_le_half_of_admissible h.2.1 hLoop v r
  have h₄ := incidence_class_le_half_of_admissible h.2.1 hLoop w s
  omega

/-- A vertex of a minimal counterexample has at most one nontrivial incidence
class. The ordinary circuit missing the discharged class uses two
distinct labels outside that class. -/
theorem IsMinimalIncidenceCounterexample.nontrivial_class_unique_at_vertex
    {Q E : Type*} [Fintype Q] {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) (v : Q) (r s : E)
    (hr : 2 ≤ ((quotientIncidences ends F v).filter (fun e => label v e = r)).card)
    (hs : 2 ≤ ((quotientIncidences ends F v).filter (fun e => label v e = s)).card) :
    r = s := by
  by_contra hrs
  let A := quotientIncidences ends F v
  let T := A.filter (fun e => label v e = r)
  let U := A.filter (fun e => label v e = s)
  have hDis : Disjoint T U := by
    rw [Finset.disjoint_left]
    intro e he hf
    exact hrs ((mem_filter.mp he).2.symm.trans (mem_filter.mp hf).2)
  have hSub : T ∪ U ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have hSize : (T ∪ U).card = 2 * T.card := by
    rw [card_union_of_disjoint hDis]
    have he := h.nontrivial_class_sizes_equal hLoop v v r s hr hs
    change T.card = U.card at he
    omega
  have hFull : T ∪ U = A := by
    apply eq_of_subset_of_card_le hSub
    rw [hSize]
    exact h.degree_le_twice_nontrivial_class hLoop v r hr v
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < T.card from hr)
  obtain ⟨hxI,hxr⟩ := mem_filter.mp hx
  obtain ⟨hyI,hyr⟩ := mem_filter.mp hy
  obtain ⟨k,C,i,hC,_,_,_,hOrd,_,j,hji,hjVertex,hjEmpty⟩ :=
    h.discharge_circuit_counts hLoop v x y hxI hyI hne (hxr.trans hyr.symm)
  rw [hxr] at hjEmpty
  change T ∩ C j = ∅ at hjEmpty
  have hLabel (e : E) (he : e ∈ quotientIncidences ends (C j) v) : label v e = s := by
    obtain ⟨heC,heV⟩ := mem_filter.mp he
    have heA : e ∈ A := mem_filter.mpr ⟨(hC j).1 heC,heV⟩
    have heEither : e ∈ T ∪ U := hFull.symm ▸ heA
    rcases mem_union.mp heEither with heT | heU
    · exact ((notMem_empty e) (hjEmpty ▸ mem_inter.mpr ⟨heT,heC⟩)).elim
    · exact (mem_filter.mp heU).2
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (quotientIncidences ends (C j) v).card by
    rw [(hC j).2.1.2.1 v hjVertex]
    decide)
  exact hab (hOrd j hji v a b ha hb ((hLabel a ha).trans (hLabel b hb).symm))

/-- A class of size two already gives the degree-four conclusion of
Theorem 6.5. The remaining switches concern class size at least three. -/
theorem IsMinimalIncidenceCounterexample.degree_le_four_of_class_size_two
    {Q E : Type*} [Fintype Q] {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) (v : Q) (r : E)
    (hr : ((quotientIncidences ends F v).filter (fun e => label v e = r)).card = 2) :
    ∀ w, (quotientIncidences ends F w).card ≤ 4 := by
  intro w
  simpa only [hr] using h.degree_le_twice_nontrivial_class hLoop v r hr.ge w

end OverfullWork.ChenShan
