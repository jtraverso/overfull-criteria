module

public import OverfullWork.ChenShanLemma527
public import OverfullWork.ChenShanBoundaryFootprintSchedule
public import OverfullWork.ChenShanFanZhangFourVertex

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring MultiGraph.GeneralCopies
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] [Nonempty I]

/-- The first selection of Lemma 5.29. For each color choose a copy of
every edge of the reserved joining graph. The choices form matchings
of the original graph and use disjoint edges across colors. -/
theorem exists_lemma529_reserved_joining_matchings
    (G : SimpleGraph V) (U : I → Finset V) (F : SimpleGraph I)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (a s : ℕ) (hSize : F.edgeFinset.card ≤ 3)
    (hOutside : ∀ i v, v ∈ U i → (G.neighborFinset v \ U i).card ≤ a)
    (hCap : ∀ b ∈ F.edgeFinset, s + 6*a ≤ (ordinaryJoiningBundle G U b).card) :
    ∃ H : Fin s → Finset (Sym2 V),
      (∀ c, H c ⊆ G.edgeFinset) ∧
      (∀ c, (H c).card = F.edgeFinset.card) ∧
      (∀ c e f, e ∈ H c → f ∈ H c → e ≠ f → Disjoint e.toFinset f.toFinset) ∧
      (Pairwise fun c c' => Disjoint (H c) (H c')) ∧
      (∀ c, (H c).image (Sym2.map (ordinaryQuotient U).part) = F.edgeFinset) ∧
      ∀ c b, b ∈ F.edgeFinset → (H c ∩ ordinaryJoiningBundle G U b).card = 1 := by
  let colors (_ : Sym2 I) := (univ : Finset (Fin s))
  let copies := ordinaryJoiningBundle G U
  have hOcc (c : Fin s) :
      (∅ : Finset V).card + 2*(F.edgeFinset.filter (fun b => c ∈ colors b)).card ≤ 6 := by
    have h : (F.edgeFinset.filter (fun b => c ∈ colors b)).card ≤ 3 :=
      (card_filter_le _ _).trans hSize
    simp only [card_empty,zero_add]
    omega
  have hFoot (e : Sym2 V) : e.toFinset.card ≤ 2 := by
    induction e using Sym2.inductionOn with
    | hf x y =>
      rw [Sym2.toFinset_mk_eq]
      exact (card_insert_le _ _).trans_eq (by simp)
  have hND (b : Sym2 I) (hb : b ∈ F.edgeFinset) : ¬ b.IsDiag := fun h =>
    F.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp hb) h
  have hInc (b : Sym2 I) (hb : b ∈ F.edgeFinset) (v : V) :
      ((copies b).filter (fun e => v ∈ e.toFinset)).card ≤ a :=
    ordinary_joining_bundle_incidence_le G U hDis a hOutside ⟨b,hND b hb⟩ v
  have hRoom (b : Sym2 I) (hb : b ∈ F.edgeFinset) :
      (colors b).card + 6*a ≤ (copies b).card := by simpa [colors] using hCap b hb
  obtain ⟨assign,_,hSep⟩ := exists_boundary_footprint_schedule_of_card F.edgeFinset colors copies
    Sym2.toFinset (fun _ => (∅ : Finset V)) 2 6 a (by
      intro c
      rw [Finset.filter_congr_decidable F.edgeFinset (fun b => c ∈ colors b) _]
      exact hOcc c) hFoot hInc hRoom
  let chosen (c : Fin s) (b : ↥F.edgeFinset) := assign b ⟨c,mem_univ _⟩
  have hProjection (c : Fin s) (b : ↥F.edgeFinset) :
      Sym2.map (ordinaryQuotient U).part (chosen c b).val = b.val :=
    (mem_filter.mp (chosen c b).property).2.2
  let take (c : Fin s) : ↥F.edgeFinset ↪ Sym2 V :=
    ⟨fun b => (chosen c b).val,fun b b' he => Subtype.ext
      ((hProjection c b).symm.trans ((congrArg (Sym2.map (ordinaryQuotient U).part) he).trans
        (hProjection c b')))⟩
  let H (c : Fin s) := univ.map (take c)
  refine ⟨H,?_,?_,?_,?_,?_,?_⟩
  · intro c e he
    obtain ⟨b,_,rfl⟩ := mem_map.mp he
    exact (mem_filter.mp (chosen c b).property).1
  · intro c
    simp [H]
  · intro c e f he hf hn
    obtain ⟨b,_,rfl⟩ := mem_map.mp he
    obtain ⟨b',_,rfl⟩ := mem_map.mp hf
    exact hSep b b' ⟨c,mem_univ _⟩ ⟨c,mem_univ _⟩
      (fun he => hn (congrArg (take c) he)) rfl
  · intro c c' hn
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨b,_,rfl⟩ := mem_map.mp he
    obtain ⟨b',_,he'⟩ := mem_map.mp he'
    have hbb : b' = b := Subtype.ext
      ((hProjection c' b').symm.trans ((congrArg (Sym2.map (ordinaryQuotient U).part) he').trans
        (hProjection c b)))
    subst b'
    exact hn (congrArg Subtype.val ((assign b).injective (Subtype.ext he'.symm)))
  · intro c
    ext b
    constructor
    · intro hb
      obtain ⟨e,he,rfl⟩ := mem_image.mp hb
      obtain ⟨j,_,rfl⟩ := mem_map.mp he
      exact (hProjection c j).symm ▸ j.property
    · intro hb
      let j : ↥F.edgeFinset := ⟨b,hb⟩
      exact mem_image.mpr ⟨take c j,mem_map.mpr ⟨j,mem_univ _,rfl⟩,hProjection c j⟩
  · intro c b hb
    let j : ↥F.edgeFinset := ⟨b,hb⟩
    have hSingle : H c ∩ ordinaryJoiningBundle G U b = {take c j} := by
      ext e
      constructor
      · intro he
        obtain ⟨heH,heB⟩ := mem_inter.mp he
        obtain ⟨j',_,rfl⟩ := mem_map.mp heH
        have hh : j' = j := Subtype.ext ((hProjection c j').symm.trans (mem_filter.mp heB).2.2)
        exact mem_singleton.mpr (congrArg (take c) hh)
      · intro he
        obtain rfl := mem_singleton.mp he
        exact mem_inter.mpr ⟨mem_map.mpr ⟨j,mem_univ _,rfl⟩,(chosen c j).property⟩
    rw [hSingle,card_singleton]

/-- Every initial selected matching crosses a whole union exactly as
its projection does. -/
theorem lemma529_reserved_matching_whole_cut (U : I → Finset V) (F : SimpleGraph I)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hCover : univ.biUnion U = univ)
    (A : Finset (Sym2 V))
    (hCard : A.card = F.edgeFinset.card)
    (hProj : A.image (Sym2.map (ordinaryQuotient U).part) = F.edgeFinset)
    (S : Finset I) :
    (A.filter (boundaryCrosses (S.biUnion U))).card = OddCutDeficit.cutEdges F S := by
  let project := Sym2.map (ordinaryQuotient U).part
  have hInj : Set.InjOn project A :=
    injOn_of_card_image_eq (hProj ▸ hCard.symm)
  have hLabel (v : V) : v ∈ S.biUnion U ↔ (ordinaryQuotient U).part v ∈ S := by
    constructor
    · intro hv
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
      rwa [ordinaryQuotient_part U hDis i hv]
    · intro hv
      have hc : v ∈ univ.biUnion U := hCover.symm ▸ mem_univ _
      obtain ⟨i,_,hvi⟩ := mem_biUnion.mp hc
      rw [ordinaryQuotient_part U hDis i hvi] at hv
      exact mem_biUnion.mpr ⟨i,hv,hvi⟩
  have hCut (e : Sym2 V) : boundaryCrosses (S.biUnion U) e ↔ boundaryCrosses S (project e) := by
    induction e using Sym2.inductionOn with
    | hf x y =>
      dsimp only [project]
      rw [Sym2.map_mk,boundary_crosses_mk,boundary_crosses_mk]
      simp only [CopyCrosses,hLabel]
  rw [OddCutDeficit.cutEdges_eq_multigraph,← boundary_matching_cut_eq]
  have hEq : (A.filter (boundaryCrosses (S.biUnion U))).image project =
      F.edgeFinset.filter (boundaryCrosses S) := by
    ext e
    rw [← hProj]
    constructor
    · intro he
      obtain ⟨b,hb,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_image.mpr ⟨b,(mem_filter.mp hb).1,rfl⟩,(hCut b).mp (mem_filter.mp hb).2⟩
    · intro he
      obtain ⟨hImage,hS⟩ := mem_filter.mp he
      obtain ⟨b,hb,hbe⟩ := mem_image.mp hImage
      have hbe' : project b = e := hbe
      have hS' : boundaryCrosses S (project b) := by rwa [hbe']
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,(hCut b).mpr hS'⟩,hbe⟩
  rw [← hEq,card_image_of_injOn (hInj.mono (filter_subset _ _))]

/-- Exact deletion accounting before the virtual copies are added.
The number of crossings removed is the number of selected colors
times the crossing count of the reserved joining graph. -/
theorem lemma529_reserved_deletion_cuts (G : SimpleGraph V) (U : I → Finset V) (F : SimpleGraph I)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hCover : univ.biUnion U = univ)
    (s : ℕ) (H : Fin s → Finset (Sym2 V))
    (hSub : ∀ c, H c ⊆ G.edgeFinset)
    (hCard : ∀ c, (H c).card = F.edgeFinset.card)
    (hProj : ∀ c, (H c).image (Sym2.map (ordinaryQuotient U).part) = F.edgeFinset)
    (hPair : Pairwise fun c c' => Disjoint (H c) (H c')) (S : Finset I) :
    let X := S.biUnion U
    let left := G.edgeFinset \ univ.biUnion H
    (left.filter (boundaryCrosses X)).card + s * OddCutDeficit.cutEdges F S =
      (MultiGraph.ofSimpleGraph G).cutSize X := by
  intro X left
  let gone := univ.biUnion H
  have hGoneSub : gone ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨c,_,he⟩ := mem_biUnion.mp he
    exact hSub c he
  have hCross : gone.filter (boundaryCrosses X) = univ.biUnion (fun c => (H c).filter (boundaryCrosses X)) := by
    ext e
    simp only [gone,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨⟨c,hc,he⟩,hX⟩
      exact ⟨c,hc,he,hX⟩
    · rintro ⟨c,hc,he,hX⟩
      exact ⟨⟨c,hc,he⟩,hX⟩
  have hGone : (gone.filter (boundaryCrosses X)).card = s * OddCutDeficit.cutEdges F S := by
    have hPieces : (↑(univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
        (fun c => (H c).filter (boundaryCrosses X)) :=
      fun c _ c' _ hn => (hPair hn).mono (filter_subset _ _) (filter_subset _ _)
    rw [hCross,card_biUnion hPieces]
    have hEach (c : Fin s) : ((H c).filter (boundaryCrosses X)).card = OddCutDeficit.cutEdges F S :=
      lemma529_reserved_matching_whole_cut U F hDis hCover (H c) (hCard c) (hProj c) S
    simp [hEach]
  have hDiff : left.filter (boundaryCrosses X) =
      G.edgeFinset.filter (boundaryCrosses X) \ gone.filter (boundaryCrosses X) := by
    ext e
    simp only [left,gone,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨he,hn⟩,hx⟩
      exact ⟨⟨he,hx⟩,fun h => hn h.1⟩
    · rintro ⟨⟨he,hx⟩,hn⟩
      exact ⟨⟨he,fun h => hn ⟨h,hx⟩⟩,hx⟩
  rw [hDiff,← hGone,card_sdiff_add_card_eq_card (filter_subset_filter _ hGoneSub),boundary_matching_cut_eq]

/-- The three cases of the cut estimate in Lemma 5.29, expressed in
terms of the number of virtual families crossing the cut. -/
theorem lemma529_augmented_cut_budget
    (h a s r₀ original remaining reserved virtual : ℕ)
    (hVirtual : virtual ≤ 2)
    (hDelete : remaining + s*reserved = original)
    (hReserve : r₀*reserved ≤ original)
    (hOne : virtual = 1 → h ≤ original ∧ (reserved = 1 ∨ reserved = 3))
    (hZero : virtual = 0 → reserved = 0 ∨ reserved = 2)
    (hThreeBudget : h + 2*s ≤ 3*r₀)
    (hTwoBudget : a + s ≤ r₀) (hSmall : 2*a ≤ h-s) :
    (∀ C : ℕ, C ≤ a → C ≤ remaining → (virtual = 0 → 2*C ≤ original) →
      2*C ≤ remaining + virtual*(h-s)) ∧
    (∀ C : ℕ, C ≤ h-s → (0 < C → 0 < virtual) →
      2*C ≤ remaining + virtual*(h-s)) := by
  constructor
  · intro C hC _ hEven
    by_cases hz : virtual = 0
    · rcases hZero hz with he | he
      · rw [he,mul_zero,add_zero] at hDelete
        rw [hz,zero_mul,add_zero,hDelete]
        exact hEven hz
      · rw [he,mul_comm s 2] at hDelete
        rw [he,mul_comm r₀ 2] at hReserve
        omega
    · have hv : 1 ≤ virtual := by omega
      have hh := Nat.mul_le_mul_right (h-s) hv
      rw [one_mul] at hh
      omega
  · intro C hC hVC
    by_cases hz : C = 0
    · simp [hz]
    · have hv := hVC (Nat.pos_of_ne_zero hz)
      by_cases hq : virtual = 1
      · obtain ⟨hOrig,hRes⟩ := hOne hq
        rw [hq,one_mul]
        rcases hRes with he | he
        · rw [he,mul_one] at hDelete
          omega
        · rw [he,mul_comm s 3] at hDelete
          rw [he,mul_comm r₀ 3] at hReserve
          omega
      · have he : virtual = 2 := by omega
        rw [he]
        omega

/-- Canonical forms used to check the cut alternatives. The virtual
families are the two pairs of the auxiliary perfect matching. -/
def lemma529VirtualPairs : Finset (Fin 4 × Fin 4) := {(0,1),(2,3)}

def lemma529ReservedPairs (star : Bool) : Finset (Fin 4 × Fin 4) :=
  if star then {(0,1),(0,2),(0,3)} else lemma529VirtualPairs

def lemma529PairCrossings (S : Finset (Fin 4)) (pairs : Finset (Fin 4 × Fin 4)) : ℕ :=
  (pairs.filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S)).card

/-- The normalized matching and star cut alternatives of Lemma 5.29. -/
theorem lemma529_four_label_cut_alternatives :
    ∀ (S : Finset (Fin 4)) (star : Bool),
      let q := lemma529PairCrossings S lemma529VirtualPairs
      let m := lemma529PairCrossings S (lemma529ReservedPairs star)
      q ≤ 2 ∧
      (q = 1 → Odd S.card ∧ (m = 1 ∨ m = 3)) ∧
      (q = 0 → Even S.card ∧ (m = 0 ∨ m = 2)) := by
  decide

private theorem lemma529_disjoint_neighbor_lower {C W : Type*} [Fintype C]
    (F : C → Finset W) (S : Finset W) (a : ℕ)
    (hSize : S.card ≤ 6) (hLoad : ∀ v, (univ.filter (fun c => v ∈ F c)).card ≤ a) :
    Fintype.card C - 6*a ≤ (univ.filter (fun c => Disjoint S (F c))).card := by
  let bad : Finset C := univ.filter (fun c => ¬ Disjoint S (F c))
  have hSub : bad ⊆ S.biUnion (fun v => univ.filter (fun c => v ∈ F c)) := by
    intro c hc
    obtain ⟨v,h₁,h₂⟩ := not_disjoint_iff.mp (mem_filter.mp hc).2
    exact mem_biUnion.mpr ⟨v,h₁,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩
  have hBad : bad.card ≤ 6*a := calc
    _ ≤ ∑ v ∈ S, (univ.filter (fun c => v ∈ F c)).card :=
      (card_le_card hSub).trans card_biUnion_le
    _ ≤ ∑ _v ∈ S, a := sum_le_sum (fun v _ => hLoad v)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right a hSize
  have hSplit : (univ.filter (fun c => Disjoint S (F c))).card + bad.card = Fintype.card C := by
    have hc : univ.filter (fun c => Disjoint S (F c)) = badᶜ := by
      ext c
      simp [bad]
    rw [hc,card_compl]
    have hn := card_le_univ bad
    omega
  omega

/-- The Hall pairing of the two families of lifted paths. Each path
uses at most six vertices, and each vertex occurs at most a times on
either side. -/
theorem lemma529_pair_disjoint_paths {A B W : Type*} [Fintype A] [Fintype B]
    (left : A → Finset W) (right : B → Finset W) (a : ℕ)
    (hSame : Fintype.card A = Fintype.card B)
    (hLarge : 12*a ≤ Fintype.card B)
    (hLsize : ∀ c, (left c).card ≤ 6) (hRsize : ∀ c, (right c).card ≤ 6)
    (hLload : ∀ v, (univ.filter (fun c => v ∈ left c)).card ≤ a)
    (hRload : ∀ v, (univ.filter (fun c => v ∈ right c)).card ≤ a) :
    ∃ p : A ≃ B, ∀ c, Disjoint (left c) (right (p c)) := by
  let d := Fintype.card B - 6*a
  refine DenseHall.exists_matching (fun x y => Disjoint (left x) (right y)) d hSame (by dsimp [d]; omega)
    (fun c => by
      rw [Finset.filter_congr_decidable (univ : Finset B) (fun y => Disjoint (left c) (right y)) _]
      exact lemma529_disjoint_neighbor_lower right (left c) a (hLsize c) hRload) ?_
  intro c
  have ht := lemma529_disjoint_neighbor_lower left (right c) a (hRsize c) hLload
  have he : (univ.filter (fun x => Disjoint (right c) (left x))) =
      univ.filter (fun x => Disjoint (left x) (right c)) := by
    ext x
    simp only [mem_filter,disjoint_comm]
  rw [he,hSame] at ht
  rw [Finset.filter_congr_decidable (univ : Finset A) (fun x => Disjoint (left x) (right c)) _]
  exact ht

/-- The augmented labels distinguish physical edges from copies in
each of the two virtual families. -/
abbrev Lemma529Edge (V : Type*) (k : ℕ) := Sym2 V ⊕ (Bool × Fin k)

noncomputable def lemma529AugmentedEnds (part : V → I) (virt : Bool → I × I)
    {k : ℕ} : Lemma529Edge V k → I × I
  | .inl e => (part (endpoints e).1,part (endpoints e).2)
  | .inr e => virt e.1

noncomputable def lemma529AugmentedEdges (part : V → I) (left : Finset (Sym2 V)) (k : ℕ) :
    Finset (Lemma529Edge V k) :=
  (left.filter (fun e => part (endpoints e).1 ≠ part (endpoints e).2)).disjSum univ

noncomputable def lemma529IncidenceLabel (part : V → I) {k : ℕ}
    (q : I) : Lemma529Edge V k → V ⊕ Bool
  | .inl e => .inl (if part (endpoints e).1 = q then (endpoints e).1 else (endpoints e).2)
  | .inr e => .inr e.1

omit [Fintype I] [Nonempty I] in
/-- The size of a quotient cut is the number of physical crossings
plus k times the number of virtual families crossing it. -/
theorem lemma529_augmented_cut_card (part : V → I) (virt : Bool → I × I)
    (left : Finset (Sym2 V)) (k : ℕ) (S : Finset I) :
    let X := univ.filter (fun v => part v ∈ S)
    (crossingCopies (lemma529AugmentedEnds part virt) (lemma529AugmentedEdges part left k) S).card =
      (left.filter (boundaryCrosses X)).card +
        (univ.filter (fun b => CopyCrosses S (virt b))).card * k := by
  intro X
  let active := univ.filter (fun b => CopyCrosses S (virt b))
  have hPhys (e : Sym2 V) : boundaryCrosses X e ↔
      CopyCrosses S (part (endpoints e).1,part (endpoints e).2) := by
    conv_lhs => rw [← endpoints_eq e,boundary_crosses_mk]
    simp only [X,CopyCrosses,mem_filter,mem_univ,true_and]
  have hEq : crossingCopies (lemma529AugmentedEnds part virt) (lemma529AugmentedEdges part left k) S =
      (left.filter (boundaryCrosses X)).disjSum (active ×ˢ (univ : Finset (Fin k))) := by
    ext e
    cases e with
    | inl e =>
      simp only [crossingCopies,lemma529AugmentedEdges,mem_filter,inl_mem_disjSum,
        lemma529AugmentedEnds,hPhys]
      by_cases he : part (endpoints e).1 = part (endpoints e).2
      · simp [CopyCrosses,he]
      · simp [he]
    | inr e =>
      simp [crossingCopies,lemma529AugmentedEdges,lemma529AugmentedEnds,active]
  rw [hEq,card_disjSum,card_product,card_univ,Fintype.card_fin]

omit [Fintype V] [Fintype I] [Nonempty I] in
/-- A virtual incidence class has at most k crossings and can occur
only when its own family crosses. -/
theorem lemma529_virtual_class_cut_bound (part : V → I) (virt : Bool → I × I)
    (left : Finset (Sym2 V)) (k : ℕ) (S : Finset I) (q : I) (b : Bool) :
    let C := classCutCopies (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part)
      (lemma529AugmentedEdges part left k) S q (.inr b)
    C.card ≤ k ∧ (0 < C.card → CopyCrosses S (virt b)) := by
  intro C
  letI : DecidableEq (V ⊕ Bool) := Classical.decEq _
  have hShape (e : Lemma529Edge V k) (he : e ∈ C) :
      ∃ j : Fin k, e = .inr (b,j) ∧ CopyCrosses S (virt b) := by
    have hc : lemma529IncidenceLabel part q e = .inr b := (mem_filter.mp he).2
    have hx : CopyCrosses S (lemma529AugmentedEnds part virt e) :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2
    cases e with
    | inl e => simp [lemma529IncidenceLabel] at hc
    | inr e =>
      have heq : e.1 = b := Sum.inr.inj hc
      exact ⟨e.2,congrArg Sum.inr (Prod.ext heq rfl),heq ▸ hx⟩
  have hSub : C ⊆ (∅ : Finset (Sym2 V)).disjSum ({b} ×ˢ (univ : Finset (Fin k))) := by
    intro e he
    obtain ⟨j,rfl,_⟩ := hShape e he
    simp
  refine ⟨(card_le_card hSub).trans_eq (by simp),?_⟩
  intro hc
  obtain ⟨e,he⟩ := card_pos.mp hc
  obtain ⟨j,_,hx⟩ := hShape e he
  exact hx

omit [Fintype I] [Nonempty I] in
private theorem lemma529_physical_crosses (part : V → I) (S : Finset I) (e : Sym2 V) :
    boundaryCrosses (univ.filter (fun v => part v ∈ S)) e ↔
      CopyCrosses S (part (endpoints e).1,part (endpoints e).2) := by
  conv_lhs => rw [← endpoints_eq e,boundary_crosses_mk]
  simp only [CopyCrosses,mem_filter,mem_univ,true_and]

omit [Fintype I] [Nonempty I] in
/-- A physical class charges only surviving edges incident with the
original vertex named by the class. -/
theorem lemma529_physical_class_cut_bound (part : V → I) (virt : Bool → I × I)
    (left : Finset (Sym2 V)) (k : ℕ) (S : Finset I) (q : I) (v : V) :
    let X := univ.filter (fun x => part x ∈ S)
    let C := classCutCopies (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part)
      (lemma529AugmentedEdges part left k) S q (.inl v)
    C.card ≤ (left.filter (fun e => boundaryCrosses X e ∧ v ∈ e)).card := by
  intro X C
  letI : DecidableEq (V ⊕ Bool) := Classical.decEq _
  let D := left.filter (fun e => boundaryCrosses X e ∧ v ∈ e)
  have hSub : C ⊆ D.disjSum (∅ : Finset (Bool × Fin k)) := by
    intro e he
    obtain ⟨hInc,hClass⟩ := mem_filter.mp he
    obtain ⟨hCut,_⟩ := mem_filter.mp hInc
    obtain ⟨hEdge,hCross⟩ := mem_filter.mp hCut
    cases e with
    | inl e =>
      apply inl_mem_disjSum.mpr
      refine mem_filter.mpr ⟨(mem_filter.mp (inl_mem_disjSum.mp hEdge)).1,
        (lemma529_physical_crosses part S e).mpr hCross,?_⟩
      rw [← endpoints_eq e,Sym2.mem_iff]
      have h := Sum.inl.inj hClass
      by_cases hp : part (endpoints e).1 = q
      · exact Or.inl ((ite_eq_left hp).symm.trans h).symm
      · exact Or.inr ((ite_eq_right hp).symm.trans h).symm
    | inr e => simp [lemma529IncidenceLabel] at hClass
  refine (card_le_card hSub).trans_eq ?_
  rw [card_disjSum,card_empty,add_zero]

omit [Fintype I] [Nonempty I] in
theorem lemma529_original_class_card (G : SimpleGraph V) (X : Finset V) (v : V) :
    (G.edgeFinset.filter (fun e => boundaryCrosses X e ∧ v ∈ e)).card =
      crossingIncidence (MultiGraph.ofSimpleGraph G) X v := by
  let g := MultiGraph.ofSimpleGraph G
  have hAll : ordinaryBoundaryCopies G G.edgeFinset = univ := by
    ext e
    simp only [mem_ordinary_boundary_copies,mem_univ,iff_true]
    apply mem_edgeFinset.mpr
    by_contra he
    have hp := e.2.isLt
    change e.2.val < g.mult e.1 at hp
    simp [g,MultiGraph.ofSimpleGraph,he] at hp
  have hc := ordinary_boundary_copy_filter_card G G.edgeFinset Subset.rfl
    (fun e => boundaryCrosses X e ∧ v ∈ e)
  rw [hAll] at hc
  have heq : (univ : Finset (Copies g)).filter (fun e => boundaryCrosses X e.1 ∧ v ∈ e.1) =
      quotientIncidences (ends g) (crossingCopies (ends g) univ X) v := by
    ext e
    simp only [quotientIncidences,crossingCopies,mem_filter,mem_univ,true_and,incident_iff]
    conv_lhs => rw [← endpoints_eq e.1,boundary_crosses_mk,endpoints_eq]
    simp only [ends]
  calc
    _ = _ := by
      rw [← heq]
      convert hc.symm using 1 <;>
        (apply congrArg Finset.card; ext e; simp only [mem_filter])
    _ = _ := original_cut_incidence_copy_card g X v

set_option maxHeartbeats 800000 in
/-- With the matching or star cut alternatives, the two-family quotient
satisfies the class inequalities (5.17) after the initial deletion. -/
theorem lemma529_augmented_compatible_cut_bounds (G : SimpleGraph V)
    (U : I → Finset V) (F : SimpleGraph I) (virt : Bool → I × I)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hCover : univ.biUnion U = univ)
    (hPartsOdd : ∀ i, Odd (U i).card)
    (h a s r₀ : ℕ)
    (hReg : (MultiGraph.ofSimpleGraph G).IsRegularOfDegree h)
    (hOdd : ∀ X : Finset V, Odd X.card → h ≤ (MultiGraph.ofSimpleGraph G).cutSize X)
    (hExterior : ∀ i v, v ∈ U i → crossingIncidence (MultiGraph.ofSimpleGraph G) (U i) v ≤ a)
    (hReserve : ∀ S : Finset I,
      r₀ * OddCutDeficit.cutEdges F S ≤ (MultiGraph.ofSimpleGraph G).cutSize (S.biUnion U))
    (H : Fin s → Finset (Sym2 V))
    (hSub : ∀ c, H c ⊆ G.edgeFinset)
    (hCard : ∀ c, (H c).card = F.edgeFinset.card)
    (hProj : ∀ c, (H c).image (Sym2.map (ordinaryQuotient U).part) = F.edgeFinset)
    (hPair : Pairwise fun c c' => Disjoint (H c) (H c'))
    (hAlt : ∀ S : Finset I,
      let q := (univ.filter (fun b => CopyCrosses S (virt b))).card
      let m := OddCutDeficit.cutEdges F S
      (q = 1 → Odd S.card ∧ (m = 1 ∨ m = 3)) ∧
      (q = 0 → Even S.card ∧ (m = 0 ∨ m = 2)))
    (hThree : h + 2*s ≤ 3*r₀) (hTwo : a+s ≤ r₀) (hSmall : 2*a ≤ h-s) :
    let part := (ordinaryQuotient U).part
    let left := G.edgeFinset \ univ.biUnion H
    let edges := lemma529AugmentedEdges part left (h-s)
    ∀ (S : Finset I) (q : I) (l : V ⊕ Bool),
      2 * (classCutCopies (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part)
        edges S q l).card ≤ (crossingCopies (lemma529AugmentedEnds part virt) edges S).card := by
  intro part left edges S q l
  let g := MultiGraph.ofSimpleGraph G
  let X := S.biUnion U
  let vcount := (univ.filter (fun b => CopyCrosses S (virt b))).card
  have hXeq : univ.filter (fun v => part v ∈ S) = X := by
    ext v
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hCover.symm ▸ (mem_univ v : v ∈ univ))
      rw [show part v = i from ordinaryQuotient_part U hDis i hi] at hv
      exact mem_biUnion.mpr ⟨i,hv,hi⟩
    · intro hv
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
      rwa [show part v = i from ordinaryQuotient_part U hDis i hv]
  have hParity : X.card % 2 = S.card % 2 := by
    have hParts : (S : Set I).PairwiseDisjoint U := fun i _ j _ hn => hDis hn
    choose f hf using hPartsOdd
    have hs : X.card = 2*(∑ i ∈ S, f i) + S.card := by
      rw [show X.card = ∑ i ∈ S, (U i).card from card_biUnion hParts]
      simp only [hf,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one]
    omega
  have hDelete := lemma529_reserved_deletion_cuts G U F hDis hCover s H hSub hCard hProj hPair S
  have hCut := lemma529_augmented_cut_card part virt left (h-s) S
  dsimp only at hCut
  rw [hXeq] at hCut
  have hV : vcount ≤ 2 := (card_filter_le _ _).trans_eq (by decide)
  have hOne (hv : vcount = 1) : h ≤ g.cutSize X ∧
      (OddCutDeficit.cutEdges F S = 1 ∨ OddCutDeficit.cutEdges F S = 3) := by
    obtain ⟨hs,hm⟩ := (hAlt S).1 hv
    exact ⟨hOdd X (Nat.odd_iff.mpr (hParity.trans (Nat.odd_iff.mp hs))),hm⟩
  have hZero (hv : vcount = 0) : OddCutDeficit.cutEdges F S = 0 ∨ OddCutDeficit.cutEdges F S = 2 :=
    ((hAlt S).2 hv).2
  obtain ⟨hPhysical,hVirtual⟩ := lemma529_augmented_cut_budget h a s r₀ (g.cutSize X)
    (left.filter (boundaryCrosses X)).card (OddCutDeficit.cutEdges F S) vcount hV hDelete
    (hReserve S) hOne hZero hThree hTwo hSmall
  rw [hCut]
  rcases l with v | b
  · let C := (classCutCopies (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part)
        edges S q (.inl v)).card
    have hPhys := lemma529_physical_class_cut_bound part virt left (h-s) S q v
    dsimp only at hPhys
    rw [hXeq] at hPhys
    have hOrig : C ≤ crossingIncidence g X v := by
      refine hPhys.trans ?_
      rw [← lemma529_original_class_card G X v]
      exact card_le_card (filter_subset_filter _ sdiff_subset)
    have hOutside : crossingIncidence g X v ≤ a := by
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hCover.symm ▸ (mem_univ v : v ∈ univ))
      refine le_trans ?_ (hExterior i v hi)
      rw [crossingIncidence,crossingIncidence,ite_eq_left hi]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
      intro w hw
      apply mem_compl.mpr
      intro hwi
      have hSame : w ∈ X ↔ v ∈ X := by
        rw [← hXeq]
        simp only [mem_filter,mem_univ,true_and,part]
        rw [ordinaryQuotient_part U hDis i hwi,ordinaryQuotient_part U hDis i hi]
      by_cases hv : v ∈ X
      · rw [ite_eq_left hv] at hw
        exact (mem_compl.mp hw) (hSame.mpr hv)
      · rw [ite_eq_right hv] at hw
        exact hv (hSame.mp hw)
    refine hPhysical C (hOrig.trans hOutside) (hPhys.trans (card_le_card ?_)) ?_
    · intro e he
      exact mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.1⟩
    · intro hv
      have he := Nat.even_iff.mp ((hAlt S).2 hv).1
      have heX : Even X.card := Nat.even_iff.mpr (hParity.trans he)
      exact (Nat.mul_le_mul_left 2 hOrig).trans (twice_crossing_le_cut_of_even g hReg hOdd X heX v)
  · obtain ⟨hle,hFamily⟩ := lemma529_virtual_class_cut_bound part virt left (h-s) S q b
    refine hVirtual _ hle (fun hp => card_pos.mpr ⟨b,?_⟩)
    exact mem_filter.mpr ⟨mem_univ _,hFamily hp⟩

/-- The auxiliary perfect matching in the canonical four-label model. -/
def lemma529VirtualEnds (b : Bool) : Fin 4 × Fin 4 :=
  if b then (2,3) else (0,1)

omit [Fintype V] [Fintype I] [Nonempty I] in
theorem lemma529_virtual_families_eq_pair_crossings (S : Finset (Fin 4)) :
    (univ.filter (fun b => CopyCrosses S (lemma529VirtualEnds b))).card =
      lemma529PairCrossings S lemma529VirtualPairs := by
  have hInj : Function.Injective lemma529VirtualEnds := by
    intro b b' he
    cases b <;> cases b' <;> simp_all [lemma529VirtualEnds]
  have hFull : (univ : Finset Bool).image lemma529VirtualEnds = lemma529VirtualPairs := by
    ext p
    simp [lemma529VirtualPairs,lemma529VirtualEnds,or_comm]
  rw [← card_image_of_injective _ hInj]
  unfold lemma529PairCrossings
  apply congrArg Finset.card
  rw [← hFull]
  ext p
  have hm (b : Bool) : b ∈ univ.filter (fun b => CopyCrosses S (lemma529VirtualEnds b)) ↔
      CopyCrosses S (lemma529VirtualEnds b) := by simp
  constructor
  · intro hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_image.mpr ⟨b,mem_univ _,rfl⟩,(hm b).mp hb⟩
  · intro hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    obtain ⟨b,_,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨b,(hm b).mpr hc,rfl⟩

omit [Fintype V] [Fintype I] [Nonempty I] in
theorem lemma529_reserved_graph_eq_pair_crossings (F : SimpleGraph (Fin 4)) (star : Bool)
    (hF : F.edgeFinset = (lemma529ReservedPairs star).image (fun e => s(e.1,e.2)))
    (S : Finset (Fin 4)) :
    OddCutDeficit.cutEdges F S = lemma529PairCrossings S (lemma529ReservedPairs star) := by
  let pairs := lemma529ReservedPairs star
  let proj (p : Fin 4 × Fin 4) := s(p.1,p.2)
  have hOrient (p : Fin 4 × Fin 4) (hp : p ∈ pairs) : p.1 < p.2 := by
    cases star <;> simp only [pairs,lemma529ReservedPairs,Bool.false_eq_true,ite_false,ite_true,
      lemma529VirtualPairs,mem_insert,mem_singleton] at hp
    · rcases hp with rfl | rfl <;> decide
    · rcases hp with rfl | rfl | rfl <;> decide
  have hInj : Set.InjOn proj pairs := by
    intro p hp q hq he
    rcases Sym2.mk_eq_mk_iff.mp he with h | h
    · exact h
    · have hp' := hOrient p hp
      have hq' := hOrient q hq
      rw [h] at hp'
      exact (not_lt_of_ge hq'.le hp').elim
  rw [OddCutDeficit.cutEdges_eq_multigraph]
  have heq : (inferInstance : DecidableEq (Fin 4)) = Classical.decEq _ := Subsingleton.elim _ _
  have hCut : (F.edgeFinset.filter (boundaryCrosses S)).card =
      @SimpleGraph.MultiGraph.cutSize (Fin 4) _ (Classical.decEq _) (SimpleGraph.MultiGraph.ofSimpleGraph F) S :=
    boundary_matching_cut_eq F S
  rw [← heq] at hCut
  rw [← hCut,hF]
  unfold lemma529PairCrossings
  change ((pairs.image proj).filter (boundaryCrosses S)).card = _
  have hEq : (pairs.image proj).filter (boundaryCrosses S) =
      (pairs.filter (fun e => CopyCrosses S e)).image proj := by
    ext e
    constructor
    · intro he
      obtain ⟨hI,hX⟩ := mem_filter.mp he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hI
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(boundary_crosses_mk S p.1 p.2).mp hX⟩,rfl⟩
    · intro he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_image.mpr ⟨p,(mem_filter.mp hp).1,rfl⟩,
        (boundary_crosses_mk S p.1 p.2).mpr (mem_filter.mp hp).2⟩
  rw [hEq,card_image_of_injOn (hInj.mono (filter_subset _ _))]
  apply congrArg Finset.card
  ext e
  rw [@Finset.mem_filter _ (fun x => CopyCrosses S x) (fun _ => Classical.propDecidable _) pairs e]
  simp only [pairs,mem_filter,CopyCrosses]

/-- In the deleted quotient every vertex has even degree. The
reserved forest deletes an odd number of incidences at each label
per selected color, and the virtual matching contributes h-s there. -/
theorem lemma529_augmented_even_degree (G : SimpleGraph V)
    (U : I → Finset V) (F : SimpleGraph I) (virt : Bool → I × I)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hCover : univ.biUnion U = univ)
    (hPartsOdd : ∀ i, Odd (U i).card)
    (h hS : ℕ) (hLe : hS ≤ h) (hReg : (MultiGraph.ofSimpleGraph G).IsRegularOfDegree h)
    (H : Fin hS → Finset (Sym2 V))
    (hSub : ∀ c, H c ⊆ G.edgeFinset) (hCard : ∀ c, (H c).card = F.edgeFinset.card)
    (hProj : ∀ c, (H c).image (Sym2.map (ordinaryQuotient U).part) = F.edgeFinset)
    (hPair : Pairwise fun c c' => Disjoint (H c) (H c'))
    (hLoopVirt : ∀ b, (virt b).1 ≠ (virt b).2)
    (hVirt : ∀ i, (univ.filter (fun b => CopyCrosses {i} (virt b))).card = 1)
    (hReserved : ∀ i, OddCutDeficit.cutEdges F {i} = 1 ∨ OddCutDeficit.cutEdges F {i} = 3) :
    let part := (ordinaryQuotient U).part
    let left := G.edgeFinset \ univ.biUnion H
    let edges := lemma529AugmentedEdges part left (h-hS)
    ∀ i, Even (quotientIncidences (lemma529AugmentedEnds part virt) edges i).card := by
  intro part left edges i
  let g := MultiGraph.ofSimpleGraph G
  have hX : univ.filter (fun v => part v ∈ ({i} : Finset I)) = U i := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro hv
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp (hCover.symm ▸ (mem_univ v : v ∈ univ))
      have he : part v = j := ordinaryQuotient_part U hDis j hj
      exact (he.symm.trans hv) ▸ hj
    · exact ordinaryQuotient_part U hDis i
  have hLoop (e : Lemma529Edge V (h-hS)) (he : e ∈ edges) :
      (lemma529AugmentedEnds part virt e).1 ≠ (lemma529AugmentedEnds part virt e).2 := by
    cases e with
    | inl e =>
      change part (endpoints e).1 ≠ part (endpoints e).2
      exact (mem_filter.mp (inl_mem_disjSum.mp he)).2
    | inr e => exact hLoopVirt e.1
  rw [← crossingCopies_singleton_eq_incident _ _ i hLoop]
  have hCut := lemma529_augmented_cut_card part virt left (h-hS) {i}
  dsimp only at hCut
  rw [hX,hVirt i,one_mul] at hCut
  rw [hCut]
  have hDel := lemma529_reserved_deletion_cuts G U F hDis hCover hS H hSub hCard hProj hPair {i}
  dsimp only at hDel
  rw [singleton_biUnion] at hDel
  change (left.filter (boundaryCrosses (U i))).card + hS * OddCutDeficit.cutEdges F {i} =
    g.cutSize (U i) at hDel
  have hID := g.regular_cut_identity hReg (U i)
  rw [g.twiceInternal_eq] at hID
  have hOdd := Nat.odd_iff.mp (hPartsOdd i)
  have hMod : g.cutSize (U i) % 2 = h % 2 := by
    have he : (h * (U i).card) % 2 = h % 2 := by
      rw [Nat.mul_mod,hOdd,mul_one,Nat.mod_mod]
    omega
  apply Nat.even_iff.mpr
  rcases hReserved i with he | he
  · rw [he,mul_one] at hDel
    omega
  · rw [he,mul_comm hS 3] at hDel
    omega

/-- Apply Theorem 5.16 to the actual two-family quotient in Lemma 5.29.
The hypotheses on label cuts separate the normalization from the
physical selection and the incidence-class argument. -/
theorem lemma529_augmented_compatible_decomposition (G : SimpleGraph V)
    (U : I → Finset V) (F : SimpleGraph I) (virt : Bool → I × I)
    (hI : Fintype.card I ≤ 4)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hCover : univ.biUnion U = univ)
    (hPartsOdd : ∀ i, Odd (U i).card)
    (h a s r₀ : ℕ) (hs : s ≤ h)
    (hReg : (MultiGraph.ofSimpleGraph G).IsRegularOfDegree h)
    (hOdd : ∀ X : Finset V, Odd X.card → h ≤ (MultiGraph.ofSimpleGraph G).cutSize X)
    (hExterior : ∀ i v, v ∈ U i → crossingIncidence (MultiGraph.ofSimpleGraph G) (U i) v ≤ a)
    (hReserve : ∀ S : Finset I,
      r₀ * OddCutDeficit.cutEdges F S ≤ (MultiGraph.ofSimpleGraph G).cutSize (S.biUnion U))
    (H : Fin s → Finset (Sym2 V))
    (hSub : ∀ c, H c ⊆ G.edgeFinset)
    (hCard : ∀ c, (H c).card = F.edgeFinset.card)
    (hProj : ∀ c, (H c).image (Sym2.map (ordinaryQuotient U).part) = F.edgeFinset)
    (hPair : Pairwise fun c c' => Disjoint (H c) (H c'))
    (hLoopVirt : ∀ b, (virt b).1 ≠ (virt b).2)
    (hVirt : ∀ i, (univ.filter (fun b => CopyCrosses {i} (virt b))).card = 1)
    (hAlt : ∀ S : Finset I,
      let q := (univ.filter (fun b => CopyCrosses S (virt b))).card
      let m := OddCutDeficit.cutEdges F S
      (q = 1 → Odd S.card ∧ (m = 1 ∨ m = 3)) ∧
      (q = 0 → Even S.card ∧ (m = 0 ∨ m = 2)))
    (hThree : h + 2*s ≤ 3*r₀) (hTwo : a+s ≤ r₀) (hSmall : 2*a ≤ h-s) :
    let part := (ordinaryQuotient U).part
    let left := G.edgeFinset \ univ.biUnion H
    let edges := lemma529AugmentedEdges part left (h-s)
    HasCompatibleCircuitDecomposition (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part) edges := by
  intro part left edges
  have hLoop (e : Lemma529Edge V (h-s)) (he : e ∈ edges) :
      (lemma529AugmentedEnds part virt e).1 ≠ (lemma529AugmentedEnds part virt e).2 := by
    cases e with
    | inl e =>
      change part (endpoints e).1 ≠ part (endpoints e).2
      exact (mem_filter.mp (inl_mem_disjSum.mp he)).2
    | inr e => exact hLoopVirt e.1
  exact compatible_decomposition_of_order_le_four _ _ _ hI hLoop
    (lemma529_augmented_even_degree G U F virt hDis hCover hPartsOdd h s hs hReg H hSub hCard
      hProj hPair hLoopVirt hVirt (fun i => ((hAlt {i}).1 (hVirt i)).2))
    (lemma529_augmented_compatible_cut_bounds G U F virt hDis hCover hPartsOdd h a s r₀ hReg
      hOdd hExterior hReserve H hSub hCard hProj hPair hAlt hThree hTwo hSmall)

omit [Fintype V] [Fintype I] [Nonempty I] in
/-- The normalized matching and star supply the hypotheses used by
the two-family quotient decomposition. -/
theorem lemma529_normalized_label_data (F : SimpleGraph (Fin 4)) (star : Bool)
    (hF : F.edgeFinset = (lemma529ReservedPairs star).image (fun e => s(e.1,e.2))) :
    (∀ b, (lemma529VirtualEnds b).1 ≠ (lemma529VirtualEnds b).2) ∧
    (∀ i, (univ.filter (fun b => CopyCrosses {i} (lemma529VirtualEnds b))).card = 1) ∧
    ∀ S : Finset (Fin 4),
      let q := (univ.filter (fun b => CopyCrosses S (lemma529VirtualEnds b))).card
      let m := @OddCutDeficit.cutEdges (Fin 4) _ (Classical.decEq _) F _ S
      (q = 1 → Odd S.card ∧ (m = 1 ∨ m = 3)) ∧
      (q = 0 → Even S.card ∧ (m = 0 ∨ m = 2)) := by
  refine ⟨by decide,?_,?_⟩
  · intro i
    rw [lemma529_virtual_families_eq_pair_crossings]
    exact (show ∀ j : Fin 4, lemma529PairCrossings {j} lemma529VirtualPairs = 1 by decide) i
  · intro S
    dsimp only
    rw [lemma529_virtual_families_eq_pair_crossings]
    have he : (inferInstance : DecidableEq (Fin 4)) = Classical.decEq _ := Subsingleton.elim _ _
    rw [← he,lemma529_reserved_graph_eq_pair_crossings F star hF]
    exact (lemma529_four_label_cut_alternatives S star).2

omit [Fintype V] [Fintype I] [Nonempty I] in
/-- Concrete sufficient margins for the paper's choice
s = floor(h/100). -/
theorem lemma529_initial_selection_margins (h a r₀ : ℕ)
    (hSmall : 2400*a + 200 ≤ h) (hReserve : 4*h ≤ 5*r₀) :
    let s := h/100
    s ≤ h ∧ 12*a < s ∧ s + 6*a ≤ r₀ ∧
      h + 2*s ≤ 3*r₀ ∧ a+s ≤ r₀ ∧ 2*a ≤ h-s := by
  dsimp only
  omega

omit [Fintype I] [Nonempty I] in
/-- The initial physical selection and the compatible decomposition of
the remaining augmented quotient in the normalized four-part case. -/
theorem exists_lemma529_normalized_circuit_selection
    (G : SimpleGraph V) (U : Fin 4 → Finset V) (F : SimpleGraph (Fin 4)) (star : Bool)
    (hF : F.edgeFinset = (lemma529ReservedPairs star).image (fun e => s(e.1,e.2)))
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hCover : univ.biUnion U = univ)
    (hPartsOdd : ∀ i, Odd (U i).card) (h a r₀ : ℕ)
    (hReg : (MultiGraph.ofSimpleGraph G).IsRegularOfDegree h)
    (hOdd : ∀ X : Finset V, Odd X.card → h ≤ (MultiGraph.ofSimpleGraph G).cutSize X)
    (hExterior : ∀ i v, v ∈ U i → crossingIncidence (MultiGraph.ofSimpleGraph G) (U i) v ≤ a)
    (hReserve : ∀ S : Finset (Fin 4),
      r₀ * OddCutDeficit.cutEdges F S ≤ (MultiGraph.ofSimpleGraph G).cutSize (S.biUnion U))
    (hBundle : ∀ b ∈ F.edgeFinset, r₀ ≤ (ordinaryJoiningBundle G U b).card)
    (hSmall : 2400*a + 200 ≤ h) (hMass : 4*h ≤ 5*r₀) :
    let s := h/100
    let part := (ordinaryQuotient U).part
    ∃ H : Fin s → Finset (Sym2 V),
      (∀ c, H c ⊆ G.edgeFinset) ∧
      (∀ c e f, e ∈ H c → f ∈ H c → e ≠ f → Disjoint e.toFinset f.toFinset) ∧
      (Pairwise fun c c' => Disjoint (H c) (H c')) ∧
      (∀ c, (H c).image (Sym2.map part) = F.edgeFinset) ∧
      (∀ c b, b ∈ F.edgeFinset → (H c ∩ ordinaryJoiningBundle G U b).card = 1) ∧
      HasCompatibleCircuitDecomposition (lemma529AugmentedEnds part lemma529VirtualEnds)
        (lemma529IncidenceLabel part) (lemma529AugmentedEdges part (G.edgeFinset \ univ.biUnion H) (h-s)) := by
  intro s part
  obtain ⟨hs,_,hCap,hThree,hTwo,ha⟩ := lemma529_initial_selection_margins h a r₀ hSmall hMass
  have hSize : F.edgeFinset.card ≤ 3 := by
    rw [hF]
    exact card_image_le.trans (by cases star <;> decide)
  have hOutside (i : Fin 4) (v : V) (hv : v ∈ U i) :
      (G.neighborFinset v \ U i).card ≤ a := by
    have h := hExterior i v hv
    rw [crossingIncidence,ite_eq_left hv] at h
    have he : G.neighborFinset v \ U i = (U i)ᶜ.filter (fun w => G.Adj v w) := by
      ext w
      simp [mem_neighborFinset,and_comm]
    rw [he,card_filter]
    simpa [MultiGraph.ofSimpleGraph,mem_edgeSet] using h
  obtain ⟨H,hG,hHCard,hMatch,hPair,hProj,hUsed⟩ :=
    exists_lemma529_reserved_joining_matchings G U F hDis a s hSize hOutside
      (fun b hb => hCap.trans (hBundle b hb))
  obtain ⟨hLoop,hVirt,hAlt⟩ := lemma529_normalized_label_data F star hF
  have he : (inferInstance : DecidableEq (Fin 4)) = Classical.decEq _ := Subsingleton.elim _ _
  have hReserve₀ (S : Finset (Fin 4)) :
      r₀ * @OddCutDeficit.cutEdges (Fin 4) _ (Classical.decEq _) F _ S ≤
        (MultiGraph.ofSimpleGraph G).cutSize (S.biUnion U) := by
    rw [← he]
    exact hReserve S
  have hProj₀ (c : Fin s) : (H c).image (Sym2.map part) = F.edgeFinset := by
    ext e
    rw [mem_image]
    have hm := Finset.ext_iff.mp (hProj c) e
    exact (@Finset.mem_image _ _
      (@Sym2.instDecidableEq (Fin 4) (Classical.decEq _)) _ _ _).symm.trans hm
  exact ⟨H,hG,hMatch,hPair,hProj₀,hUsed,
    lemma529_augmented_compatible_decomposition G U F lemma529VirtualEnds (by decide)
      hDis hCover hPartsOdd h a s r₀ hs hReg hOdd hExterior hReserve₀
      H hG hHCard hProj hPair hLoop hVirt hAlt hThree hTwo ha⟩

end OverfullWork.ChenShan
