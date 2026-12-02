module

public import OverfullWork.ChenShanAugmentedExteriorOccurrences
public import OverfullWork.ChenShanChordOrdinaryIntervals
public import OverfullWork.ChenShanMarkedPermutationOccurrences

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion InducedDigraphSampling
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {h f ℓ s n : ℕ} {core A B : Finset V} {D G W : Digraph V}
variable {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}

private theorem interval_disjoint (c : Fin h × Fin f) :
    ∀ i j, i ≤ 2*ℓ → j ≤ 2*ℓ → i ≠ j →
      Disjoint (I.interval c i) (I.interval c j) := by
  intro i j hi hj hne
  apply disjoint_left.mpr
  intro v hvi hvj
  have hf : 0 < f := by have := I.hf; omega
  have ht : 0 < 2*ℓ := by have := I.hℓ; omega
  have hIdx : (c.1,canonicalSpecialPosition hf ht c.2 i) ≠ (c.1,canonicalSpecialPosition hf ht c.2 j) :=
    fun he => hne (canonicalSpecialPosition_injOn I.hf ht c.2 hi hj
      (show canonicalSpecialPosition hf ht c.2 i = canonicalSpecialPosition hf ht c.2 j from congrArg Prod.snd he))
  exact disjoint_left.mp (I.cluster_disjoint hIdx) hvi hvj

variable {P : PaletteSpecialFactorWitness I}

abbrev SpecialMarkIndex (s h f : ℕ) := Fin s × (Fin h × Fin f)

/-- The unmarked arcs of one replacement, with their tail indices. -/
abbrev PaletteSpecialFactorReplacement.Unmarked (Q : PaletteSpecialFactorReplacement P W)
    (b : SpecialMarkIndex s h f) (π : Equiv.Perm ↥core) :=
  UnmarkedSuccessors ((Q.paths b.2 b.1).induceOnCore core (fun _ _ => I.cluster_in_core _)) π

noncomputable def PaletteSpecialFactorReplacement.restoredEnds
    (Q : PaletteSpecialFactorReplacement P W) (b : SpecialMarkIndex s h f) (π : Equiv.Perm ↥core) :
    Q.Unmarked b π ⊕ (Fin (2*ℓ) × Fin n) → ↥core × ↥core :=
  intervalOccurrenceEnds ((P.realization.paths b.2 b.1).induceOnCore core
    (fun _ _ => I.cluster_in_core _)) (fun v => (v.val,π v.val))

abbrev PaletteSpecialFactorReplacement.RestoredPhase (Q : PaletteSpecialFactorReplacement P W)
    (b : SpecialMarkIndex s h f) (π : Equiv.Perm ↥core) (u : Fin 2) :=
  {e // (if (Q.restoredEnds b π e).1.val ∈ A then false else true) = decide (u ≠ 0)}

def PaletteSpecialFactorReplacement.phaseAux (Q : PaletteSpecialFactorReplacement P W)
    (b : SpecialMarkIndex s h f) (π : Equiv.Perm ↥core) (u : Fin 2) (e : Q.RestoredPhase b π u) : Prop :=
  match e.val with
  | .inl _ => False
  | .inr (i,lane) => (P.realization.paths b.2 b.1).vertex i.val lane ∈ P.realization.U b.2 b.1 i.val

abbrev PaletteSpecialFactorReplacement.CompletedPhase (Q : PaletteSpecialFactorReplacement P W)
    (b : SpecialMarkIndex s h f) (π : Equiv.Perm ↥core) (u : Fin 2) :=
  {e // ¬ Q.phaseAux b π u e} ⊕ P.ExteriorOccurrences b.2 b.1 u

noncomputable def PaletteSpecialFactorReplacement.completedPhaseEnds
    (Q : PaletteSpecialFactorReplacement P W)
    (b : SpecialMarkIndex s h f) (π : Equiv.Perm ↥core) (u : Fin 2) :
    Q.CompletedPhase b π u → V × V :=
  Sum.elim (fun a => Prod.map Subtype.val Subtype.val (Q.restoredEnds b π a.val.val))
    (P.exteriorEnds b.2 b.1 u)

/-- The two completed phases of one restored mark, with their original occurrences. -/
def PaletteSpecialFactorReplacement.RestoredMarkedMatchings
    (Q : PaletteSpecialFactorReplacement P W)
    (c : Fin h × Fin f) (j : Fin s) (π : Equiv.Perm ↥core) : Prop :=
  ∀ u v, ∃! e, (Q.completedPhaseEnds (j,c) π u e).1 = v ∨ (Q.completedPhaseEnds (j,c) π u e).2 = v

set_option maxHeartbeats 1800000 in
/-- Restore one marked special interval and complete each of its two
colors with exactly its original exterior and augmentation copies. -/
theorem PaletteSpecialFactorReplacement.completed_marked_matchings
    {P : PaletteSpecialFactorWitness I} (Q : PaletteSpecialFactorReplacement P W)
    (c : Fin h × Fin f) (j : Fin s) (π : Equiv.Perm ↥core)
    (hCore : core = A ∪ B)
    (hSpan : HasSpanningCycle (fun x y => π x = y))
    (hMark : induced (Q.paths c j).unionPaths core ≤ ⟨fun x y => π x = y⟩)
    (hExternal : ∀ x, ¬ (induced (Q.paths c j).unionPaths core).Adj x (π x) →
      (x.val ∈ A ∧ (π x).val ∈ B) ∨ (x.val ∈ B ∧ (π x).val ∈ A)) :
    Q.RestoredMarkedMatchings c j π := by
  intro u
  let old := (Q.paths c j).induceOnCore core (fun _ _ => I.cluster_in_core _)
  let original := (P.realization.paths c j).induceOnCore core (fun _ _ => I.cluster_in_core _)
  let ends := Q.restoredEnds (j,c) π
  let side (v : ↥core) : Bool := if v.val ∈ A then false else true
  let Phase := Q.RestoredPhase (j,c) π u
  let aux := Q.phaseAux (j,c) π u
  let matched := Q.completedPhaseEnds (j,c) π u
  change ∀ v, ∃! e, (matched e).1 = v ∨ (matched e).2 = v
  have hOld : old.unionPaths = induced (Q.paths c j).unionPaths core :=
    OrderedClusterPaths.induceOnCore_unionPaths _ _ _
  have hs (v : ↥core) : (v.val ∈ A → side v = false) ∧ (v.val ∈ B → side v = true) := by
    refine ⟨fun h => ite_eq_left h,fun h => ite_eq_right ?_⟩
    exact fun ha => disjoint_left.mp I.side_disjoint ha h
  have hShores (i : Fin (2*ℓ)) (l : Fin n) :
      let e : SpecialFactorPort h f ℓ n := ((c,i),l)
      (side (original.vertex i.val l) = decide (specialFactorPortPhase e ≠ 0)) ∧
        side (original.vertex (i.val+1) l) = !side (original.vertex i.val l) := by
    intro e
    have hL : (original.vertex i.val l).val = P.portSource j e := by
      simp only [original,OrderedClusterPaths.induceOnCore,min_eq_left i.isLt.le]
      rfl
    have hR : (original.vertex (i.val+1) l).val = P.portTarget j e := by
      simp only [original,OrderedClusterPaths.induceOnCore,min_eq_left (Nat.succ_le_of_lt i.isLt)]
      rfl
    have h := P.port_shores j e
    by_cases h0 : specialFactorPortPhase e = 0
    · rw [ite_eq_left h0] at h
      have hl := (hs (original.vertex i.val l)).1 (hL.symm ▸ h.1)
      have hr := (hs (original.vertex (i.val+1) l)).2 (hR.symm ▸ h.2)
      simp [hl,hr,h0]
    · rw [ite_eq_right h0] at h
      have hl := (hs (original.vertex i.val l)).2 (hL.symm ▸ h.1)
      have hr := (hs (original.vertex (i.val+1) l)).1 (hR.symm ▸ h.2)
      simp [hl,hr,h0]
  have hEnds (l : Fin n) : old.vertex 0 l = original.vertex 0 l ∧
      old.vertex (2*ℓ) l = original.vertex (2*ℓ) l := by
    exact ⟨Subtype.ext (by simpa only [old,original,OrderedClusterPaths.induceOnCore,
      Nat.zero_min] using (Q.ends c j l).1),
      Subtype.ext (by simpa only [old,original,OrderedClusterPaths.induceOnCore,min_self] using (Q.ends c j l).2)⟩
  have hExternal' (x : UnmarkedSuccessors old π) : side (π x.val) = !side x.val := by
    rcases hExternal x.val (by simpa only [← hOld] using x.property) with h | h
    · rw [(hs x.val).1 h.1,(hs (π x.val)).2 h.2]
      rfl
    · rw [(hs x.val).2 h.1,(hs (π x.val)).1 h.2]
      rfl
  have hMatching := restore_marked_interval_and_split old original π hSpan (hOld.symm ▸ hMark)
    (fun i k hi hk hne => by
      apply disjoint_left.mpr
      intro v hvi hvk
      exact disjoint_left.mp (interval_disjoint (I := I) c i k hi hk hne)
        (by simpa only [mem_subtype] using hvi) (by simpa only [mem_subtype] using hvk))
    hEnds side hExternal' (fun i l => (hShores i l).2) (decide (u ≠ 0))
  have hPerfect : ∀ v : ↥core, ∃! e : Phase, (ends e.val).1 = v ∨ (ends e.val).2 = v := by
    intro v
    obtain ⟨e,he,hUnique⟩ := hMatching v
    exact ⟨⟨e,he.1⟩,he.2,fun y hy => Subtype.ext (hUnique y.val ⟨y.property,hy⟩)⟩
  refine replace_auxiliary_in_restored_matching (Function.Embedding.subtype (· ∈ core))
    (fun e : Phase => ends e.val) aux (P.exteriorEnds c j u) hPerfect ?_
    (P.exteriorEnds_unique c j u) ?_
  · intro v
    change _ ↔ ∃ a, (P.exteriorEnds c j u a).1 = v.val ∨ (P.exteriorEnds c j u a).2 = v.val
    rw [P.exteriorEnds_iff_auxiliary c j u v.val (hCore ▸ v.property)]
    constructor
    · rintro ⟨⟨⟨e,he⟩,hAux⟩,hAt⟩
      cases e with
      | inl x => exact False.elim hAux
      | inr p =>
        let e : SpecialFactorPort h f ℓ n := ((c,p.1),p.2)
        have hBits := (hShores p.1 p.2).1.symm.trans he
        have hPhase : specialFactorPortPhase e = u := by
          generalize specialFactorPortPhase e = w at hBits ⊢
          fin_cases w <;> fin_cases u <;> simp_all
        have hInc := hAt.imp (congrArg Subtype.val) (congrArg Subtype.val)
        refine ⟨e,rfl,hPhase,hAux,?_⟩
        simpa only [ends,restoredEnds,intervalOccurrenceEnds,Sum.elim_inr,original,OrderedClusterPaths.induceOnCore,
          min_eq_left p.1.isLt.le,min_eq_left (Nat.succ_le_of_lt p.1.isLt),PaletteSpecialFactorWitness.portSource,
          PaletteSpecialFactorWitness.portTarget,e] using hInc
    · rintro ⟨⟨⟨b,i⟩,lane⟩,hBlock,hPhase,hAux,hAt⟩
      change b = c at hBlock
      subst b
      have he : side (original.vertex i.val lane) = decide (u ≠ 0) :=
        (hShores i lane).1.trans (congrArg (fun p : Fin 2 => decide (p ≠ 0)) hPhase)
      refine ⟨⟨⟨.inr (i,lane),he⟩,hAux⟩,?_⟩
      rcases hAt with h | h
      · exact Or.inl (Subtype.ext (by simpa only [ends,restoredEnds,intervalOccurrenceEnds,Sum.elim_inr,original,
          OrderedClusterPaths.induceOnCore,min_eq_left i.isLt.le,PaletteSpecialFactorWitness.portSource] using h))
      · exact Or.inr (Subtype.ext (by simpa only [ends,restoredEnds,intervalOccurrenceEnds,Sum.elim_inr,original,
          OrderedClusterPaths.induceOnCore,min_eq_left (Nat.succ_le_of_lt i.isLt),PaletteSpecialFactorWitness.portTarget] using h))
  · intro v hv
    exact P.exteriorEnds_outside c j u v (fun h => hv ⟨v,hCore.symm ▸ h⟩ rfl)

/-- The removed marks in a replacement family are exactly its
individual interval path systems, indexed by round and interval. -/
theorem PaletteSpecialFactorReplacement.induced_arcUnion_eq_marks
    {P : PaletteSpecialFactorWitness I} (Q : PaletteSpecialFactorReplacement P W) :
    induced Q.arcUnion core =
      ⨆ b : Fin s × (Fin h × Fin f), induced (Q.paths b.2 b.1).unionPaths core := by
  ext x y
  change Q.arcUnion.Adj x.val y.val ↔ _
  unfold PaletteSpecialFactorReplacement.arcUnion
  rw [Digraph.iSup_adj,Digraph.iSup_adj]
  constructor
  · rintro ⟨j,⟨b,i⟩,hl,hx,hy⟩
    refine ⟨(j,b),?_⟩
    exact Digraph.iSup_adj.mpr ⟨hl,i.val,Nat.zero_le _,i.isLt,hx.symm,hy.symm⟩
  · rintro ⟨⟨j,b⟩,hb⟩
    obtain ⟨l,i,_,hi,hx,hy⟩ := Digraph.iSup_adj.mp hb
    exact ⟨j,⟨b,⟨i,hi⟩⟩,l,hx.symm,hy.symm⟩

/-- The tail indices of the unmarked arcs give distinct occurrences in
the union of the cycles with the marked intervals removed. -/
noncomputable def PaletteSpecialFactorReplacement.unmarkedArcIndex
    (Q : PaletteSpecialFactorReplacement P W) {t : ℕ}
    (cycles : Fin t → Equiv.Perm ↥core) (owner : SpecialMarkIndex s h f ≃ Fin t)
    (hMark : ∀ b, induced (Q.paths b.2 b.1).unionPaths core ≤ ⟨fun x y => cycles (owner b) x = y⟩)
    (hDis : ∀ i j, i ≠ j → ∀ v, cycles i v ≠ cycles j v) :
    (Σ b, Q.Unmarked b (cycles (owner b))) ↪
      {a : ↥core × ↥core // (matchingUnion cycles \ induced Q.arcUnion core).Adj a.1 a.2} where
  toFun p := ⟨(p.2.val,cycles (owner p.1) p.2.val), by
    refine ⟨⟨owner p.1,rfl⟩,?_⟩
    rw [Q.induced_arcUnion_eq_marks]
    intro h
    obtain ⟨b,hb⟩ := Digraph.iSup_adj.mp h
    have he : b = p.1 := by
      by_contra hn
      exact hDis _ _ (fun he => hn (owner.injective he)) p.2.val (hMark b hb)
    subst b
    let old := (Q.paths p.1.2 p.1.1).induceOnCore core (fun _ _ => I.cluster_in_core _)
    have hOld : old.unionPaths = induced (Q.paths p.1.2 p.1.1).unionPaths core :=
      OrderedClusterPaths.induceOnCore_unionPaths _ _ _
    have hNot : ¬ old.unionPaths.Adj p.2.val (cycles (owner p.1) p.2.val) := p.2.property
    apply hNot
    exact (congrArg (fun D : Digraph ↥core => D.Adj p.2.val (cycles (owner p.1) p.2.val)) hOld).mpr hb⟩
  inj' := by
    rintro ⟨b,x⟩ ⟨c,y⟩ he
    have ht : x.val = y.val := congrArg (fun a => a.val.1) he
    have hh : cycles (owner b) x.val = cycles (owner c) y.val :=
      congrArg (fun a => a.val.2) he
    have hbc : b = c := by
      by_contra hn
      exact hDis _ _ (fun he => hn (owner.injective he)) x.val (by simpa only [ht] using hh)
    subst c
    exact congrArg (Sigma.mk b) (Subtype.ext ht)

@[simp] theorem PaletteSpecialFactorReplacement.unmarkedArcIndex_ends
    (Q : PaletteSpecialFactorReplacement P W) {t : ℕ}
    (cycles : Fin t → Equiv.Perm ↥core) (owner : SpecialMarkIndex s h f ≃ Fin t)
    (hMark : ∀ b, induced (Q.paths b.2 b.1).unionPaths core ≤ ⟨fun x y => cycles (owner b) x = y⟩)
    (hDis : ∀ i j, i ≠ j → ∀ v, cycles i v ≠ cycles j v)
    (p : Σ b, Q.Unmarked b (cycles (owner b))) :
    (Q.unmarkedArcIndex cycles owner hMark hDis p).val = (p.2.val,cycles (owner p.1) p.2.val) := rfl

/-- Restore all the marks in a family of edge-disjoint cycles. The
unmarked endpoints use the global physical graph and the marked
arcs use their original special phases. -/
theorem PaletteSpecialFactorReplacement.complete_marked_family
    {P : PaletteSpecialFactorWitness I} (Q : PaletteSpecialFactorReplacement P W)
    {t : ℕ} (cycles : Fin t → Equiv.Perm ↥core)
    (owner : (Fin s × (Fin h × Fin f)) ≃ Fin t) (hCore : core = A ∪ B)
    (hSpan : ∀ i, HasSpanningCycle (fun x y => cycles i x = y))
    (hMark : ∀ b, induced (Q.paths b.2 b.1).unionPaths core ≤ ⟨fun x y => cycles (owner b) x = y⟩)
    (hDis : ∀ i j, i ≠ j → ∀ v, cycles i v ≠ cycles j v)
    (hCross : ∀ x y : ↥core, (matchingUnion cycles \ induced Q.arcUnion core).Adj x y →
      (x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A)) :
    ∀ b, Q.RestoredMarkedMatchings b.2 b.1 (cycles (owner b)) := by
  let marks (i : Fin t) := induced (Q.paths (owner.symm i).2 (owner.symm i).1).unionPaths core
  have hMarks (i : Fin t) : marks i ≤ ⟨fun x y => cycles i x = y⟩ := by
    simpa only [marks,owner.apply_symm_apply] using hMark (owner.symm i)
  have hEq : (⨆ i, marks i) = induced Q.arcUnion core := by
    rw [Q.induced_arcUnion_eq_marks]
    ext x y
    rw [Digraph.iSup_adj,Digraph.iSup_adj]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨owner.symm i,hi⟩
    · rintro ⟨b,hb⟩
      refine ⟨owner b,?_⟩
      change (induced (Q.paths (owner.symm (owner b)).2 (owner.symm (owner b)).1).unionPaths core).Adj x y
      rwa [owner.symm_apply_apply]
  intro b
  apply Q.completed_marked_matchings b.2 b.1 (cycles (owner b)) hCore (hSpan _) (hMark b)
  intro x hx
  have hn : ¬ (marks (owner b)).Adj x (cycles (owner b) x) := by
    change ¬ (induced (Q.paths (owner.symm (owner b)).2 (owner.symm (owner b)).1).unionPaths core).Adj
      x (cycles (owner b) x)
    rwa [owner.symm_apply_apply]
  let a := (unmarked_successors_equiv cycles marks hMarks hDis) ⟨owner b,⟨x,hn⟩⟩
  have ha := a.property
  change (matchingUnion cycles \ (⨆ i, marks i)).Adj x (cycles (owner b) x) at ha
  rw [hEq] at ha
  exact hCross _ _ ha

end OverfullWork.ChenShan
