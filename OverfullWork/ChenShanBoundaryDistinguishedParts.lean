module

public import OverfullWork.ChenShanBoundarySeeds

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The optional second label is present only for a nonempty second
core. There is one further label for each exceptional pair. -/
abbrev BoundaryPartLabel (B : Finset V) {Z : Type*} (P : BoundaryPattern Z) :=
  {d : Bool // d = true → B.Nonempty} ⊕ ↥P.internalPairs

def boundaryFirstPart (B : Finset V) {Z : Type*} (P : BoundaryPattern Z) : BoundaryPartLabel B P :=
  .inl ⟨false,by simp⟩

def boundarySecondPart (B : Finset V) {Z : Type*} (P : BoundaryPattern Z)
    (hB : B.Nonempty) : BoundaryPartLabel B P :=
  .inl ⟨true,fun _ => hB⟩

omit [Fintype V] in
theorem boundary_first_ne_second (B : Finset V) {Z : Type*} (P : BoundaryPattern Z)
    (hB : B.Nonempty) : boundaryFirstPart B P ≠ boundarySecondPart B P hB := by
  simp [boundaryFirstPart,boundarySecondPart]

omit [Fintype V] in
theorem boundary_part_label_card (B : Finset V) {Z : Type*} (P : BoundaryPattern Z) :
    Fintype.card (BoundaryPartLabel B P) = (if B.Nonempty then 2 else 1) + P.internalPairs.card := by
  rw [Fintype.card_sum,Fintype.card_coe]
  congr 1
  rw [Fintype.card_subtype]
  by_cases hB : B.Nonempty <;> simp [Fintype.univ_bool,hB,filter_insert,filter_singleton]

/-- Assign a vertex to its original core, to its exceptional pair, or
to its chosen core when unpaired. -/
noncomputable def distinguishedBoundaryPart (A B : Finset V)
    (P : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) (v : V) : BoundaryPartLabel B P :=
  if hA : v ∈ A then boundaryFirstPart B P else
  if hB : v ∈ B then boundarySecondPart B P ⟨v,hB⟩ else
    let z : ↥((A ∪ B)ᶜ : Finset V) := ⟨v,mem_compl.mpr (fun h => (mem_union.mp h).elim hA hB)⟩
    if hPair : ∃ p : ↥P.internalPairs, z ∈ p.val.val then .inr hPair.choose
    else if P.assignedSecond z then
      if h : B.Nonempty then boundarySecondPart B P h else boundaryFirstPart B P
    else boundaryFirstPart B P

theorem distinguished_boundary_part_first (A B : Finset V)
    (P : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) {v : V} (hv : v ∈ A) :
    distinguishedBoundaryPart A B P v = boundaryFirstPart B P := by
  simp [distinguishedBoundaryPart,hv]

theorem distinguished_boundary_part_second (A B : Finset V) (hAB : Disjoint A B)
    (P : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) {v : V} (hv : v ∈ B) :
    distinguishedBoundaryPart A B P v = boundarySecondPart B P ⟨v,hv⟩ := by
  have hn : v ∉ A := fun h => Finset.disjoint_left.mp hAB h hv
  simp [distinguishedBoundaryPart,hn,hv]

private theorem distinguished_boundary_part_of_exception (A B : Finset V)
    (P : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) (z : ↥((A ∪ B)ᶜ : Finset V)) :
    distinguishedBoundaryPart A B P z.val =
      if hPair : ∃ p : ↥P.internalPairs, z ∈ p.val.val then .inr hPair.choose
      else if P.assignedSecond z then
        if h : B.Nonempty then boundarySecondPart B P h else boundaryFirstPart B P
      else boundaryFirstPart B P := by
  have hn := mem_compl.mp z.property
  have ha : z.val ∉ A := fun h => hn (mem_union_left _ h)
  have hb : z.val ∉ B := fun h => hn (mem_union_right _ h)
  simp only [distinguishedBoundaryPart,dite_eq_right ha,dite_eq_right hb]

theorem distinguished_boundary_part_pair (A B : Finset V) (M : SimpleGraph V)
    (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (z : ↥((A ∪ B)ᶜ : Finset V))
    (p : ↥(boundaryPatternOfMatching M A B (A ∪ B)ᶜ).internalPairs)
    (hz : z ∈ p.val.val) :
    distinguishedBoundaryPart A B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ) z.val = .inr p := by
  have hExists : ∃ q : ↥(boundaryPatternOfMatching M A B (A ∪ B)ᶜ).internalPairs,
      z ∈ q.val.val := ⟨p,hz⟩
  rw [distinguished_boundary_part_of_exception,dite_eq_left hExists]
  congr 1
  exact Subtype.ext (matching_internal_edges_disjoint M A B (A ∪ B)ᶜ hPerfect
    hExists.choose.property p.property hExists.choose_spec hz)

theorem distinguished_boundary_part_unpaired (A B : Finset V)
    (P : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) (z : ↥((A ∪ B)ᶜ : Finset V))
    (hUnpaired : ¬ ∃ p ∈ P.internalPairs, z ∈ p.val) :
    distinguishedBoundaryPart A B P z.val =
      if P.assignedSecond z then
        if h : B.Nonempty then boundarySecondPart B P h else boundaryFirstPart B P
      else boundaryFirstPart B P := by
  rw [distinguished_boundary_part_of_exception]
  exact dite_eq_right (fun ⟨p,hp⟩ => hUnpaired ⟨p.val,p.property,hp⟩)

private theorem matching_exception_unpaired_of_partner_in_core (A B : Finset V)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (z : ↥((A ∪ B)ᶜ : Finset V)) (w : V) (hw : w ∈ A ∪ B)
    (hadj : M.Adj z.val w) :
    ¬ ∃ p ∈ (boundaryPatternOfMatching M A B (A ∪ B)ᶜ).internalPairs, z ∈ p.val := by
  rintro ⟨p,hp,hz⟩
  obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp hz
  have hne : z ≠ y := by simpa [hy] using p.property
  have hp' : (⟨s(z,y),by simpa using hne⟩ :
      {p : Sym2 ↥((A ∪ B)ᶜ : Finset V) // ¬ p.IsDiag}) = p := Subtype.ext hy.symm
  have hAdj := (boundaryPattern_internalPair M A B (A ∪ B)ᶜ z y hne).mp (hp' ▸ hp)
  have hEq := (hPerfect z.val).unique hAdj hadj
  exact (mem_compl.mp y.property) (hEq.symm ▸ hw)

theorem distinguished_matching_exception_assigned_first (A B : Finset V) (hAB : Disjoint A B)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (z : ↥((A ∪ B)ᶜ : Finset V)) (w : V) (hw : w ∈ A) (hadj : M.Adj z.val w) :
    distinguishedBoundaryPart A B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ) z.val =
      boundaryFirstPart B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ) := by
  rw [distinguished_boundary_part_unpaired _ _ _ _
    (matching_exception_unpaired_of_partner_in_core A B M hPerfect z w (mem_union_left _ hw) hadj)]
  have hn : ¬ (boundaryPatternOfMatching M A B (A ∪ B)ᶜ).assignedSecond z = true := by
    intro h
    obtain ⟨u,hu,hAdj⟩ := (boundaryPattern_assignedSecond M A B (A ∪ B)ᶜ z).mp h
    exact Finset.disjoint_left.mp hAB hw ((hPerfect z.val).unique hAdj hadj ▸ hu)
  rw [ite_eq_right hn]

theorem distinguished_matching_exception_assigned_second (A B : Finset V)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (z : ↥((A ∪ B)ᶜ : Finset V)) (w : V) (hw : w ∈ B) (hadj : M.Adj z.val w) :
    distinguishedBoundaryPart A B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ) z.val =
      boundarySecondPart B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ) ⟨w,hw⟩ := by
  rw [distinguished_boundary_part_unpaired _ _ _ _
    (matching_exception_unpaired_of_partner_in_core A B M hPerfect z w (mem_union_right _ hw) hadj)]
  have hYes := (boundaryPattern_assignedSecond M A B (A ∪ B)ᶜ z).mpr ⟨w,hw,hadj⟩
  rw [ite_eq_left hYes,dite_eq_left (show B.Nonempty from ⟨w,hw⟩)]

theorem distinguished_boundary_part_pair_iff (A B : Finset V) (M : SimpleGraph V)
    (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (p : ↥(boundaryPatternOfMatching M A B (A ∪ B)ᶜ).internalPairs) (v : V) :
    distinguishedBoundaryPart A B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ) v = .inr p ↔
      v ∈ Sym2.map Subtype.val p.val.val := by
  constructor
  · intro hv
    have hZ : v ∈ ((A ∪ B)ᶜ : Finset V) := by
      apply mem_compl.mpr
      intro h
      rcases mem_union.mp h with hA | hB
      · rw [distinguished_boundary_part_first _ _ _ hA] at hv
        simp [boundaryFirstPart] at hv
      · have hn : v ∉ A := by
          intro hA
          rw [distinguished_boundary_part_first _ _ _ hA] at hv
          simp [boundaryFirstPart] at hv
        simp [distinguishedBoundaryPart,hn,hB,boundarySecondPart] at hv
    let z : ↥((A ∪ B)ᶜ : Finset V) := ⟨v,hZ⟩
    by_cases h : ∃ q ∈ (boundaryPatternOfMatching M A B (A ∪ B)ᶜ).internalPairs, z ∈ q.val
    · obtain ⟨q,hq,hz⟩ := h
      have he : Sum.inr (⟨q,hq⟩ : ↥(boundaryPatternOfMatching M A B (A ∪ B)ᶜ).internalPairs) =
          Sum.inr p := (distinguished_boundary_part_pair A B M hPerfect z ⟨q,hq⟩ hz).symm.trans hv
      have hp := Sum.inr_injective he
      exact Sym2.mem_map.mpr ⟨z,by rw [← hp]; exact hz,rfl⟩
    · rw [distinguished_boundary_part_unpaired A B _ z h] at hv
      split at hv
      · split at hv <;> simp [boundaryFirstPart,boundarySecondPart] at hv
      · simp [boundaryFirstPart] at hv
  · intro hv
    obtain ⟨z,hz,rfl⟩ := Sym2.mem_map.mp hv
    exact distinguished_boundary_part_pair A B M hPerfect z p hz

/-- Every matching edge incident to an exceptional vertex remains
inside a single distinguished part. -/
theorem distinguished_matching_exception_kept (A B : Finset V) (hAB : Disjoint A B)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (z : ↥((A ∪ B)ᶜ : Finset V)) (w : V) (hAdj : M.Adj z.val w) :
    distinguishedBoundaryPart A B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ) z.val =
      distinguishedBoundaryPart A B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ) w := by
  by_cases hw : w ∈ A ∪ B
  · rcases mem_union.mp hw with ha | hb
    · exact (distinguished_matching_exception_assigned_first A B hAB M hPerfect z w ha hAdj).trans
        (distinguished_boundary_part_first A B _ ha).symm
    · exact (distinguished_matching_exception_assigned_second A B M hPerfect z w hb hAdj).trans
        (distinguished_boundary_part_second A B hAB _ hb).symm
  · let u : ↥((A ∪ B)ᶜ : Finset V) := ⟨w,mem_compl.mpr hw⟩
    have hne : z ≠ u := fun h => hAdj.ne (congrArg Subtype.val h)
    let p : ↥(boundaryPatternOfMatching M A B (A ∪ B)ᶜ).internalPairs :=
      ⟨⟨s(z,u),by simpa using hne⟩,(boundaryPattern_internalPair M A B (A ∪ B)ᶜ z u hne).mpr hAdj⟩
    exact (distinguished_boundary_part_pair A B M hPerfect z p (Sym2.mem_iff.mpr (Or.inl rfl))).trans
      (distinguished_boundary_part_pair A B M hPerfect u p (Sym2.mem_iff.mpr (Or.inr rfl))).symm

end OverfullWork.ChenShan
