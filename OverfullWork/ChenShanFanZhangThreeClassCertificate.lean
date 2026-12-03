module

public import OverfullWork.ChenShanQuotientRelabel

@[expose] public section

namespace OverfullWork.ChenShan.ThreeClassCertificate

open Finset SimpleGraph ShannonColouring

/-- An individual edge copy, with a bit for each of its two incidences. -/
structure CopySpec where
  first : Fin 4
  second : Fin 4
  markFirst : Bool
  markSecond : Bool
  deriving DecidableEq

abbrev Profile := List CopySpec

def ends (p : Profile) (e : Fin p.length) : Fin 4 × Fin 4 :=
  ((p.get e).first,(p.get e).second)

def marked (p : Profile) (v : Fin 4) (e : Fin p.length) : Bool :=
  (v == (p.get e).first && (p.get e).markFirst) ||
  (v == (p.get e).second && (p.get e).markSecond)

/-- At each vertex its marked incidences have one common label, and
each unmarked copy has a distinct label. -/
def label (p : Profile) (v : Fin 4) (e : Fin p.length) : Option (Fin p.length) :=
  if marked p v e then none else some e

structure Certificate where
  profile : Profile
  blocks : List (Finset (Fin profile.length))

def localDegree (p : Profile) (C : Finset (Fin p.length)) (v : Fin 4) : ℕ :=
  (C.filter fun e => (ends p e).1 = v ∨ (ends p e).2 = v).card

def joined (p : Profile) (C : Finset (Fin p.length)) (v w : Fin 4) : Prop :=
  v ≠ w ∧ ∃ e ∈ C, ends p e = (v,w) ∨ ends p e = (w,v)

def legalCircuit (p : Profile) (C : Finset (Fin p.length)) : Prop :=
  C.Nonempty ∧ (∀ v, localDegree p C v ≠ 0 → localDegree p C v = 2) ∧
    (∀ v w, localDegree p C v ≠ 0 → localDegree p C w ≠ 0 →
      v = w ∨ joined p C v w ∨ ∃ x, joined p C v x ∧ joined p C x w) ∧
    ∀ v, (C.filter fun e => marked p v e = true).card ≤ 1

def Valid (t : Certificate) : Prop :=
  (∀ i : Fin t.blocks.length, legalCircuit t.profile (t.blocks.get i)) ∧
  (∀ e : Fin t.profile.length, ∃ i : Fin t.blocks.length, e ∈ t.blocks.get i) ∧
  ∀ (e : Fin t.profile.length) (i j : Fin t.blocks.length),
    e ∈ t.blocks.get i → e ∈ t.blocks.get j → i = j

private theorem legalCircuit_sound (p : Profile) (C : Finset (Fin p.length))
    (h : legalCircuit p C) :
    IsQuotientCircuit (ends p) C ∧ RespectsIncidenceClasses (ends p) (label p) C := by
  classical
  have hDegree (v : Fin 4) : (quotientIncidences (ends p) C v).card = localDegree p C v := by
    congr 1
    apply filter_congr
    intro e _
    rfl
  have hAdj (v w : Fin 4) (hv : joined p C v w) :
      (quotientCopySupport (ends p) C).Adj v w := (support_adj_iff_copy _ _ _ _).mpr hv
  refine ⟨⟨h.1,?_,?_⟩,?_⟩
  · intro v hv
    rw [hDegree]
    exact h.2.1 v (hDegree v ▸ (card_pos.mpr hv).ne')
  · intro v w hv hw
    rcases h.2.2.1 v w (hDegree v ▸ (card_pos.mpr hv).ne')
      (hDegree w ▸ (card_pos.mpr hw).ne') with rfl | he | ⟨x,hx,hy⟩
    · exact SimpleGraph.Reachable.rfl
    · exact (hAdj _ _ he).reachable
    · exact (hAdj _ _ hx).reachable.trans (hAdj _ _ hy).reachable
  · intro v e f he hf heq
    have heC := (mem_filter.mp he).1
    have hfC := (mem_filter.mp hf).1
    by_cases heM : marked p v e = true <;> by_cases hfM : marked p v f = true
    · exact card_le_one.mp (h.2.2.2 v) e (mem_filter.mpr ⟨heC,heM⟩) f (mem_filter.mpr ⟨hfC,hfM⟩)
    · simp [label,heM,hfM] at heq
    · simp [label,heM,hfM] at heq
    · simpa [label,heM,hfM] using heq

theorem Valid.sound {t : Certificate} (h : Valid t) :
    HasCompatibleCircuitDecomposition (ends t.profile) (label t.profile) univ := by
  refine ⟨t.blocks.length,t.blocks.get,?_,?_⟩
  · intro i
    exact ⟨subset_univ _,legalCircuit_sound _ _ (h.1 i)⟩
  · intro e _
    obtain ⟨i,hi⟩ := h.2.1 e
    exact ⟨i,hi,fun j hj => h.2.2 e j i hj hi⟩

/-- Explicit witnesses for the profiles in the exploratory enumeration. -/
def catalogue : List Certificate := [
  ⟨[⟨0,2,false,true⟩, ⟨0,2,true,false⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨0,3,false,true⟩, ⟨0,3,true,true⟩, ⟨2,3,false,false⟩, ⟨2,3,false,true⟩, ⟨2,3,true,false⟩],
    [{0,1}, {2,4,6}, {3,5}, {7,8}]⟩,
  ⟨[⟨0,2,false,true⟩, ⟨0,2,true,false⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨2,3,false,false⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩],
    [{0,1}, {2,3,6}, {4,5}, {7,8}]⟩,
  ⟨[⟨0,2,false,true⟩, ⟨0,2,true,false⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,true⟩, ⟨1,3,false,false⟩],
    [{0,1}, {2,3,6,9}, {4,5}, {7,8}]⟩,
  ⟨[⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨0,3,false,true⟩, ⟨0,3,true,true⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩, ⟨2,3,true,true⟩],
    [{0,2}, {1,4,7}, {3,5}, {6,8}]⟩,
  ⟨[⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨0,3,false,true⟩, ⟨0,3,true,false⟩, ⟨1,2,false,true⟩, ⟨1,3,false,true⟩, ⟨2,3,false,true⟩, ⟨2,3,true,false⟩],
    [{0,2}, {1,3,6,7}, {4,5}, {8,9}]⟩,
  ⟨[⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩, ⟨2,3,true,false⟩],
    [{0,2}, {1,3,7}, {4,5}, {6,8}]⟩,
  ⟨[⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,true⟩, ⟨1,3,false,false⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩],
    [{0,2}, {1,3,9}, {4,5}, {6,7,8}]⟩,
  ⟨[⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,true⟩, ⟨1,2,false,true⟩, ⟨1,3,false,false⟩],
    [{0,2}, {1,3,7,9}, {4,5}, {6,8}]⟩,
  ⟨[⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,2,true,false⟩, ⟨0,3,false,false⟩, ⟨0,3,false,true⟩, ⟨0,3,true,false⟩, ⟨2,3,false,false⟩, ⟨2,3,false,true⟩, ⟨2,3,false,true⟩],
    [{0,1}, {2,3,7}, {4,5}, {6,8}]⟩,
  ⟨[⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,2,true,false⟩, ⟨0,3,false,false⟩, ⟨0,3,false,true⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,3,false,true⟩, ⟨2,3,false,false⟩, ⟨2,3,false,true⟩],
    [{0,1}, {2,3,9}, {4,5}, {6,7,8}]⟩,
  ⟨[⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,2,true,false⟩, ⟨0,3,false,false⟩, ⟨0,3,false,true⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,3,false,false⟩, ⟨1,3,false,true⟩, ⟨1,3,false,true⟩],
    [{0,1}, {2,3,6,8}, {4,5}, {7,9}]⟩,
  ⟨[⟨0,1,true,true⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,true,false⟩, ⟨1,3,false,false⟩, ⟨1,3,false,false⟩, ⟨1,3,true,false⟩],
    [{0,1,6}, {2,3,7,8}, {4,5}, {9,10}]⟩,
  ⟨[⟨0,1,true,true⟩, ⟨0,1,true,true⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,false⟩, ⟨1,3,false,false⟩, ⟨1,3,true,false⟩],
    [{0,2,6}, {1,4,8}, {3,5,7,9}]⟩,
  ⟨[⟨0,1,true,false⟩, ⟨0,2,false,true⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨2,3,false,false⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩],
    [{0,1,6}, {2,3,7}, {4,5}, {8,9}]⟩,
  ⟨[⟨0,1,true,false⟩, ⟨0,2,false,true⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,false⟩, ⟨1,3,false,false⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩],
    [{0,1,6}, {2,3,9}, {4,5}, {7,8,10}]⟩,
  ⟨[⟨0,1,true,false⟩, ⟨0,2,false,true⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,true⟩, ⟨2,3,false,false⟩],
    [{0,1,6}, {2,3,9}, {4,5}, {7,8}]⟩,
  ⟨[⟨0,1,true,false⟩, ⟨0,2,false,true⟩, ⟨0,2,true,false⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,true⟩, ⟨2,3,false,false⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩],
    [{0,3,6,7}, {1,2}, {4,5}, {8,9}]⟩,
  ⟨[⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,true⟩, ⟨2,3,true,false⟩],
    [{0,3,6,9}, {1,2}, {4,5}, {7,8}]⟩,
  ⟨[⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,false,false⟩, ⟨0,3,false,true⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,3,false,false⟩, ⟨1,3,false,true⟩, ⟨2,3,false,true⟩],
    [{0,1,6}, {2,3,9}, {4,5}, {7,8}]⟩,
  ⟨[⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,false,false⟩, ⟨0,3,false,true⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,false⟩, ⟨1,3,false,true⟩, ⟨2,3,false,false⟩, ⟨2,3,false,true⟩],
    [{0,1,6}, {2,3,10}, {4,5}, {7,8,9}]⟩,
  ⟨[⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,true⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩, ⟨2,3,true,false⟩],
    [{0,1,6}, {2,3,8}, {4,5}, {7,9}]⟩,
  ⟨[⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,true⟩, ⟨1,2,false,true⟩, ⟨1,3,false,false⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩],
    [{0,1,6}, {2,3,10}, {4,5}, {7,8,9}]⟩,
  ⟨[⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,true⟩, ⟨1,2,false,true⟩, ⟨2,3,true,false⟩],
    [{0,1,7}, {2,3,9}, {4,5}, {6,8}]⟩
]

theorem catalogue_length : catalogue.length = 23 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem catalogue_valid : ∀ i : Fin catalogue.length, Valid (catalogue.get i) := by
  unfold Valid legalCircuit localDegree joined
  set_option synthInstance.maxSize 4096 in
  decide

theorem catalogue_decomposition (i : Fin catalogue.length) :
    let p := (catalogue.get i).profile
    HasCompatibleCircuitDecomposition (ends p) (label p) univ :=
  (catalogue_valid i).sound

/-- A decomposition of a marked profile lifts when its endpoint pairs
and marks agree with the given copies. -/
theorem decomposition_of_marked_coordinates
    {E Q L : Type*} (targetEnds : E → Q × Q) (targetLabel : Q → E → L) (F : Finset E)
    (M : Q → Finset E) (p : Profile)
    (π : Fin 4 ≃ Q) (φ : Fin p.length ≃ ↥F)
    (hEnds : ∀ e, let pair := ends p e
      targetEnds (φ e).val = (π pair.1,π pair.2) ∨ targetEnds (φ e).val = (π pair.2,π pair.1))
    (hMarks : ∀ v e, Incident (ends p) e v →
      (marked p v e = true ↔ (φ e).val ∈ M (π v)))
    (hLabels : ∀ v e f, e ∈ quotientIncidences targetEnds F v → f ∈ quotientIncidences targetEnds F v →
      targetLabel v e = targetLabel v f → e = f ∨ (e ∈ M v ∧ f ∈ M v))
    (hD : HasCompatibleCircuitDecomposition (ends p) (label p) univ) :
    HasCompatibleCircuitDecomposition targetEnds targetLabel F := by
  classical
  apply compatible_decomposition_of_copy_coordinates (ends p) (label p) targetEnds targetLabel F π φ hEnds
    ?_ hD
  intro v e f he hf hEq
  have hIncident (a : Fin p.length) (ha : Incident (ends p) a v) :
      (φ a).val ∈ quotientIncidences targetEnds F (π v) := by
    apply mem_filter.mpr
    refine ⟨(φ a).property,?_⟩
    have hPair : targetEnds (φ a).val = (π (ends p a).1,π (ends p a).2) ∨
        targetEnds (φ a).val = (π (ends p a).2,π (ends p a).1) := hEnds a
    rcases hPair with h | h <;> simpa [Incident,h,π.injective.eq_iff,or_comm] using ha
  rcases hLabels (π v) _ _ (hIncident e he) (hIncident f hf) hEq with h | ⟨heM,hfM⟩
  · congr 1
    exact φ.injective (Subtype.ext h)
  · have hm : marked p v e = true := (hMarks v e he).mpr heM
    have hn : marked p v f = true := (hMarks v f hf).mpr hfM
    change label p v e = label p v f
    simp [label,hm,hn]

/-- A listed witness partitions the actual copies whenever its endpoints
and marked incidences agree under the chosen coordinates. -/
theorem decomposition_of_catalogue_coordinates
    {E Q L : Type*} (targetEnds : E → Q × Q) (targetLabel : Q → E → L) (F : Finset E)
    (M : Q → Finset E) (i : Fin catalogue.length)
    (π : Fin 4 ≃ Q) (φ : Fin (catalogue.get i).profile.length ≃ ↥F)
    (hEnds : ∀ e, let pair := ends (catalogue.get i).profile e
      targetEnds (φ e).val = (π pair.1,π pair.2) ∨ targetEnds (φ e).val = (π pair.2,π pair.1))
    (hMarks : ∀ v e, Incident (ends (catalogue.get i).profile) e v →
      (marked (catalogue.get i).profile v e = true ↔ (φ e).val ∈ M (π v)))
    (hLabels : ∀ v e f, e ∈ quotientIncidences targetEnds F v → f ∈ quotientIncidences targetEnds F v →
      targetLabel v e = targetLabel v f → e = f ∨ (e ∈ M v ∧ f ∈ M v)) :
    HasCompatibleCircuitDecomposition targetEnds targetLabel F :=
  decomposition_of_marked_coordinates targetEnds targetLabel F M (catalogue.get i).profile
    π φ hEnds hMarks hLabels (catalogue_decomposition i)

def CopySpec.swap (s : CopySpec) : CopySpec :=
  ⟨s.second,s.first,s.markSecond,s.markFirst⟩

@[simp] theorem CopySpec.swap_swap (s : CopySpec) : s.swap.swap = s := by cases s <;> rfl

def CopySpec.normalize (s : CopySpec) : CopySpec :=
  if s.second < s.first then s.swap else s

theorem CopySpec.eq_or_eq_swap_of_normalize_eq {s t : CopySpec}
    (h : s.normalize = t.normalize) : s = t ∨ s = t.swap := by
  unfold CopySpec.normalize at h
  split at h <;> split at h
  · exact Or.inl (by simpa using congrArg CopySpec.swap h)
  · exact Or.inr (by simpa using congrArg CopySpec.swap h)
  · exact Or.inr h
  · exact Or.inl h

/-- Count copies by their unordered endpoint pair and the marks at
those endpoints. Parallel copies remain distinct in the counted set. -/
def copyCounts (p : Profile) (s : CopySpec) : ℕ :=
  ((univ : Finset (Fin p.length)).filter (fun e => (p.get e).normalize = s)).card

/-- Equal counts give a bijection preserving endpoint pairs and
incidence marks. It matches the copies of each type independently. -/
theorem coordinates_of_copyCounts_eq (p q : Profile)
    (h : ∀ s, copyCounts p s = copyCounts q s) :
    ∃ φ : Fin p.length ≃ Fin q.length,
      ∀ e, p.get e = q.get (φ e) ∨ p.get e = (q.get (φ e)).swap := by
  let a (e : Fin p.length) := (p.get e).normalize
  let b (e : Fin q.length) := (q.get e).normalize
  let fiber (s : CopySpec) : {e // a e = s} ≃ {e // b e = s} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype]
      exact h s)
  let φ := (Equiv.sigmaFiberEquiv a).symm.trans
    ((Equiv.sigmaCongrRight fiber).trans (Equiv.sigmaFiberEquiv b))
  refine ⟨φ,fun e => CopySpec.eq_or_eq_swap_of_normalize_eq ?_⟩
  exact ((fiber (a e)) ⟨e,rfl⟩).property.symm

theorem decomposition_of_copyCounts_eq (p q : Profile)
    (h : ∀ s, copyCounts p s = copyCounts q s)
    (hD : HasCompatibleCircuitDecomposition (ends p) (label p) univ) :
    HasCompatibleCircuitDecomposition (ends q) (label q) univ := by
  obtain ⟨φ,hφ⟩ := coordinates_of_copyCounts_eq p q h
  let ψ : Fin p.length ≃ ↥(univ : Finset (Fin q.length)) :=
    ⟨fun e => ⟨φ e,mem_univ _⟩,fun e => φ.symm e.val,
      fun e => φ.symm_apply_apply e,fun e => Subtype.ext (φ.apply_symm_apply e.val)⟩
  have hMarked (v : Fin 4) (e : Fin p.length) : marked p v e = marked q v (φ e) := by
    rcases hφ e with he | he
    · simp only [marked,he]
    · simp only [marked,he,CopySpec.swap,Bool.or_comm]
  apply compatible_decomposition_of_copy_coordinates (ends p) (label p)
    (ends q) (label q) univ (Equiv.refl _) ψ ?_ ?_ hD
  · intro e
    rcases hφ e with he | he
    · apply Or.inl
      change ((q.get (φ e)).first,(q.get (φ e)).second) = ((p.get e).first,(p.get e).second)
      rw [he]
    · apply Or.inr
      change ((q.get (φ e)).first,(q.get (φ e)).second) = ((p.get e).second,(p.get e).first)
      rw [he]
      rfl
  · intro v e f _ _ he
    change label q v (φ e) = label q v (φ f) at he
    unfold label at he ⊢
    rw [hMarked,hMarked]
    by_cases hm : marked q v (φ e) = true <;> by_cases hn : marked q v (φ f) = true
    · simp [hm,hn]
    · simp [hm,hn] at he
    · simp [hm,hn] at he
    · have hCopies := φ.injective (Option.some.inj (by simpa only [ite_eq_right hm,ite_eq_right hn] using he))
      subst f
      rfl

theorem decomposition_of_catalogue_counts (q : Profile) (i : Fin catalogue.length)
    (h : ∀ s, copyCounts (catalogue.get i).profile s = copyCounts q s) :
    HasCompatibleCircuitDecomposition (ends q) (label q) univ :=
  decomposition_of_copyCounts_eq _ _ h (catalogue_decomposition i)

/-- Assemble the profile of an endpoint layout and its four marking sets. -/
def ofLayout (P : List (Fin 4 × Fin 4)) (codes : Fin 4 → Finset (Fin P.length)) : Profile :=
  List.ofFn fun e : Fin P.length =>
    let pair := P.get e
    ⟨pair.1,pair.2,decide (e ∈ codes pair.1),decide (e ∈ codes pair.2)⟩

theorem ofLayout_length (P : List (Fin 4 × Fin 4)) (codes : Fin 4 → Finset (Fin P.length)) :
    (ofLayout P codes).length = P.length := List.length_ofFn

/-- Any certified decomposition of the indexed marking assignment
lifts to the original copies of the endpoint layout. -/
theorem decomposition_of_layout {E Q L : Type*}
    (targetEnds : E → Q × Q) (targetLabel : Q → E → L) (F : Finset E)
    (M : Q → Finset E) (P : List (Fin 4 × Fin 4)) (codes : Fin 4 → Finset (Fin P.length))
    (π : Fin 4 ≃ Q) (φ : Fin P.length ≃ ↥F)
    (hEnds : ∀ e, let pair := P.get e
      targetEnds (φ e).val = (π pair.1,π pair.2) ∨ targetEnds (φ e).val = (π pair.2,π pair.1))
    (hMarks : ∀ v e, e ∈ codes v ↔ (φ e).val ∈ M (π v))
    (hLabels : ∀ v e f, e ∈ quotientIncidences targetEnds F v → f ∈ quotientIncidences targetEnds F v →
      targetLabel v e = targetLabel v f → e = f ∨ (e ∈ M v ∧ f ∈ M v))
    (hD : HasCompatibleCircuitDecomposition (ends (ofLayout P codes)) (label (ofLayout P codes)) univ) :
    HasCompatibleCircuitDecomposition targetEnds targetLabel F := by
  let σ := finCongr (ofLayout_length P codes)
  have hGet (e : Fin (ofLayout P codes).length) :
      (ofLayout P codes).get e =
        ⟨(P.get (σ e)).1,(P.get (σ e)).2,
          decide (σ e ∈ codes (P.get (σ e)).1),decide (σ e ∈ codes (P.get (σ e)).2)⟩ := by
    exact List.get_ofFn (fun a : Fin P.length =>
      CopySpec.mk (P.get a).1 (P.get a).2 (decide (a ∈ codes (P.get a).1))
        (decide (a ∈ codes (P.get a).2))) e
  apply decomposition_of_marked_coordinates targetEnds targetLabel F M (ofLayout P codes)
    π (σ.trans φ) ?_ ?_ hLabels hD
  · intro e
    simpa only [Equiv.trans_apply,ends,hGet] using hEnds (σ e)
  · intro v e he
    rw [Equiv.trans_apply,← hMarks v (σ e)]
    have hv : (P.get (σ e)).1 = v ∨ (P.get (σ e)).2 = v := by
      simpa only [Incident,ends,hGet] using he
    simp only [marked,hGet,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    rcases hv with h | h
    · subst v
      grind
    · subst v
      grind

end OverfullWork.ChenShan.ThreeClassCertificate
