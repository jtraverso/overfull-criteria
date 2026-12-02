module

public import OverfullWork.ChenShanSharpnessCliqueColours
public import OverfullWork.ChenShanPetersenColourObstruction

@[expose] public section

namespace OverfullWork.ChenShan.PetersenSharpness

open Finset SimpleGraph MultiGraph
open scoped Classical

private theorem positive_colour_incidence {V : Type*} [Fintype V] [DecidableEq V]
    {M : MultiGraph V} {k : ℕ} (C : M.EdgeColoring k) (x : V) (c : Fin k) :
    (C.colourGraph c).degree x = 1 ↔ ∃ e : Sym2 V, x ∈ e ∧ 0 < C.col e c := by
  constructor
  · intro h
    by_contra hn
    have hZero : (C.colourGraph c).degree x = 0 := by
      unfold MultiGraph.degree
      apply sum_eq_zero
      intro e he
      exact Nat.eq_zero_of_not_pos (fun hp => hn ⟨e,(mem_filter.mp he).2,hp⟩)
    omega
  · rintro ⟨e,he,hp⟩
    have h := C.colourGraph_degree_le_one c x
    have hle : C.col e c ≤ (C.colourGraph c).degree x := by
      change C.col e c ≤ ∑ f ∈ univ.filter (fun f : Sym2 V => x ∈ f), C.col f c
      have hin : e ∈ (univ.filter (fun f : Sym2 V => x ∈ f)) := mem_filter.mpr ⟨mem_univ _,he⟩
      exact single_le_sum (f := fun f : Sym2 V => C.col f c) (fun _ _ => Nat.zero_le _) hin
    omega

private theorem colour_incident_unique {V : Type*} [Fintype V] [DecidableEq V]
    {M : MultiGraph V} {k : ℕ} (C : M.EdgeColoring k) (c : Fin k) {x : V} {e f : Sym2 V}
    (hx : x ∈ e) (hy : x ∈ f) (he : 0 < C.col e c) (hf : 0 < C.col f c) :
    e = f :=
  ((sum_le_one_iff.mp (C.proper x c)) e f (mem_filter.mpr ⟨mem_univ _,hx⟩)
    (mem_filter.mpr ⟨mem_univ _,hy⟩) (Nat.ne_of_gt he) (Nat.ne_of_gt hf)).1

private theorem clique_missing_of_external_incidence {V : Type*} [Fintype V] [DecidableEq V]
    {M : MultiGraph V} {k : ℕ} (C : M.EdgeColoring k) (c : Fin k) (S : Finset V)
    {x : V} {e : Sym2 V} (hx : x ∈ e) (he : 0 < C.col e c) (hOut : ¬ e.toFinset ⊆ S) :
    ((C.restrictColouring S).colourGraph c).degree x = 0 := by
  have hLe := (C.restrictColouring S).colourGraph_degree_le_one c x
  by_contra hNonzero
  have h : ((C.restrictColouring S).colourGraph c).degree x = 1 := by omega
  obtain ⟨f,hf,hCol⟩ := (positive_colour_incidence (C.restrictColouring S) x c).mp h
  change 0 < (if f.toFinset ⊆ S then C.col f c else 0) at hCol
  split at hCol
  next hIn => exact hOut ((colour_incident_unique C c hx hf he hCol).symm ▸ hIn)
  next => omega

private theorem clique_missing_of_ambient_missing {V : Type*} [Fintype V] [DecidableEq V]
    {M : MultiGraph V} {k : ℕ} (C : M.EdgeColoring k) (c : Fin k) (S : Finset V) (x : V)
    (hMissing : (C.colourGraph c).degree x = 0) :
    ((C.restrictColouring S).colourGraph c).degree x = 0 := by
  have h : ((C.restrictColouring S).colourGraph c).degree x ≤ (C.colourGraph c).degree x := by
    unfold MultiGraph.degree
    apply sum_le_sum
    intro e _
    change (if e.toFinset ⊆ S then C.col e c else 0) ≤ C.col e c
    split <;> omega
  omega

/-- Two external edges of a fixed color incident with the same
contracted clique would have to attach to the same missing vertex. -/
theorem sharpness_clique_external_colour_unique {k : ℕ} (hOdd : Odd k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) (i : Fin 4) (c : Fin k)
    {x y : SharpnessVertex k} {e f : Sym2 (SharpnessVertex k)}
    (hx : x ∈ cliqueVertices i) (hy : y ∈ cliqueVertices i)
    (heX : x ∈ e) (hfY : y ∈ f) (he : 0 < C.col e c) (hf : 0 < C.col f c)
    (heOut : ¬ e.toFinset ⊆ cliqueVertices i) (hfOut : ¬ f.toFinset ⊆ cliqueVertices i) :
    e = f := by
  have hMissing := sharpness_clique_colour_missing_one hOdd C i c
  obtain ⟨z,hz⟩ := card_eq_one.mp hMissing
  have hx' : x ∈ (C.restrictColouring (cliqueVertices i)).missingSet (cliqueVertices i) c :=
    mem_filter.mpr ⟨hx,clique_missing_of_external_incidence C c _ heX he heOut⟩
  have hy' : y ∈ (C.restrictColouring (cliqueVertices i)).missingSet (cliqueVertices i) c :=
    mem_filter.mpr ⟨hy,clique_missing_of_external_incidence C c _ hfY hf hfOut⟩
  have hxy := (mem_singleton.mp (hz ▸ hx')).trans (mem_singleton.mp (hz ▸ hy')).symm
  exact colour_incident_unique C c heX (hxy.symm ▸ hfY) he hf

/-- At an unmatched ambient vertex of a clique, no external edge
of that color is incident to the contracted clique. -/
theorem sharpness_clique_external_colour_of_ambient_missing {k : ℕ} (hOdd : Odd k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) (i : Fin 4) (c : Fin k)
    {x y : SharpnessVertex k} {e : Sym2 (SharpnessVertex k)}
    (hx : x ∈ cliqueVertices i) (hy : y ∈ cliqueVertices i) (hyE : y ∈ e)
    (hMissing : (C.colourGraph c).degree x = 0) (heOut : ¬ e.toFinset ⊆ cliqueVertices i) :
    C.col e c = 0 := by
  by_contra he
  have h := sharpness_clique_colour_missing_one hOdd C i c
  obtain ⟨z,hz⟩ := card_eq_one.mp h
  have hx' : x ∈ (C.restrictColouring (cliqueVertices i)).missingSet (cliqueVertices i) c :=
    mem_filter.mpr ⟨hx,clique_missing_of_ambient_missing C c _ _ hMissing⟩
  have hy' : y ∈ (C.restrictColouring (cliqueVertices i)).missingSet (cliqueVertices i) c :=
    mem_filter.mpr ⟨hy,clique_missing_of_external_incidence C c _ hyE (Nat.pos_of_ne_zero he) heOut⟩
  have hxy := (mem_singleton.mp (hz ▸ hx')).trans (mem_singleton.mp (hz ▸ hy')).symm
  subst y
  have hOne := (positive_colour_incidence C x c).mpr ⟨e,hyE,Nat.pos_of_ne_zero he⟩
  omega

/-- Each contracted clique has an external edge of the given color
unless the unique internally missed vertex is also missed globally. -/
theorem sharpness_clique_has_colour_or_ambient_missing {k : ℕ} (hOdd : Odd k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) (i : Fin 4) (c : Fin k) :
    (∃ x ∈ cliqueVertices i, ∃ e : Sym2 (SharpnessVertex k),
      x ∈ e ∧ 0 < C.col e c ∧ ¬ e.toFinset ⊆ cliqueVertices i) ∨
      ∃ x ∈ cliqueVertices i, (C.colourGraph c).degree x = 0 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (sharpness_clique_colour_missing_one hOdd C i c)
  have hMem : x ∈ (C.restrictColouring (cliqueVertices i)).missingSet (cliqueVertices i) c := by
    rw [hx]
    exact mem_singleton_self _
  obtain ⟨hxS,hZero⟩ := mem_filter.mp hMem
  by_cases h : (C.colourGraph c).degree x = 0
  · exact Or.inr ⟨x,hxS,h⟩
  · have hd := C.colourGraph_degree_le_one c x
    have hOne : (C.colourGraph c).degree x = 1 := by omega
    obtain ⟨e,he,hPos⟩ := (positive_colour_incidence C x c).mp hOne
    refine Or.inl ⟨x,hxS,e,he,hPos,?_⟩
    intro hIn
    have hCol : 0 < (C.restrictColouring (cliqueVertices i)).col e c := by
      change 0 < (if e.toFinset ⊆ cliqueVertices i then C.col e c else 0)
      rwa [ite_eq_left hIn]
    have hOne' := (positive_colour_incidence (C.restrictColouring (cliqueVertices i)) x c).mpr ⟨e,he,hCol⟩
    omega

/-- The original vertices map to the two pentagons after contraction.
Outer index zero is the deleted vertex. -/
def contractVertex {k : ℕ} : SharpnessVertex k → Pent ⊕ Pent
  | .inl (i,_) => .inl (cliqueCenter i)
  | .inr w => .inr w

private theorem center_ne_zero (i : Fin 4) : cliqueCenter i ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  change i.val+1 = 0 at he
  omega

private theorem center_inj : Function.Injective cliqueCenter := by
  intro i j h
  have he := congrArg Fin.val h
  change i.val+1 = j.val+1 at he
  exact Fin.ext (by omega)

private theorem contract_mem_clique {k : ℕ} (i : Fin 4) (v : SharpnessVertex k) :
    contractVertex v = .inl (cliqueCenter i) ↔ v ∈ cliqueVertices i := by
  cases v with
  | inl v =>
    rw [mem_cliqueVertices]
    constructor
    · exact fun h => center_inj (Sum.inl.inj h)
    · exact fun h => congrArg Sum.inl (congrArg cliqueCenter h)
  | inr v => simp [contractVertex,cliqueVertices,mem_map]

private theorem contract_right {k : ℕ} (w : Pent) (v : SharpnessVertex k) :
    contractVertex v = .inr w ↔ v = .inr w := by
  cases v <;> simp [contractVertex]

private theorem contract_ne_deleted {k : ℕ} (v : SharpnessVertex k) :
    contractVertex v ≠ .inl 0 := by
  cases v with
  | inl v => exact fun h => center_ne_zero _ (Sum.inl.inj h)
  | inr v => exact Sum.inr_ne_inl

private theorem contract_external_distinct {k : ℕ} (hk : 3 ≤ k) (a : ExternalIndex k) :
    contractVertex (externalEnds hk a).1 ≠ contractVertex (externalEnds hk a).2 := by
  rcases a with i | (w | ⟨i,j⟩)
  · intro h
    have hh : linkLeft i = linkRight i := center_inj (Sum.inl.inj h)
    have he := congrArg Fin.val hh
    change i.val = i.val+1 at he
    omega
  · have hn : ∀ w : Pent, w ≠ w+2 := by decide
    intro h
    exact hn w (Sum.inr.inj h)
  · exact Sum.inl_ne_inr

def externalEdge {k : ℕ} (hk : 3 ≤ k) (a : ExternalIndex k) : Sym2 (SharpnessVertex k) :=
  s((externalEnds hk a).1,(externalEnds hk a).2)

private theorem external_outside_clique {k : ℕ} (hk : 3 ≤ k) (a : ExternalIndex k) (i : Fin 4) :
    ¬ (externalEdge hk a).toFinset ⊆ cliqueVertices i := by
  intro h
  have h₁ : (externalEnds hk a).1 ∈ cliqueVertices i := h (by simp [externalEdge])
  have h₂ : (externalEnds hk a).2 ∈ cliqueVertices i := h (by simp [externalEdge])
  exact contract_external_distinct hk a
    (((contract_mem_clique i _).mpr h₁).trans ((contract_mem_clique i _).mpr h₂).symm)

private theorem clique_attachment_member {k : ℕ} {e : Sym2 (SharpnessVertex k)}
    {i j : Fin 4} {x : SharpnessVertex k} {v w : Fin k} (hx : x ∈ cliqueVertices i)
    (h : x ∈ e) (he : e = s((Sum.inl (j,v) : SharpnessVertex k),.inl (j,w))) :
    e.toFinset ⊆ cliqueVertices i := by
  rw [he] at h ⊢
  have hj : j = i := by
    rcases Sym2.mem_iff.mp h with rfl | rfl
    · exact (mem_cliqueVertices _ _ _).mp hx
    · exact (mem_cliqueVertices _ _ _).mp hx
  simp [Sym2.toFinset_mk_eq,insert_subset_iff,hj]

private theorem exists_edge_colour_incidence {k : ℕ}
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) {e : Sym2 (SharpnessVertex k)}
    (he : e ∈ (sharpnessGraph k).edgeSet) : ∃! c, 0 < C.col e c := by
  have h : (∑ c, C.col e c) = 1 := by
    rw [C.sum_col]
    simp [ofSimpleGraph,he]
  have hPos : ∃ c, 0 < C.col e c := by
    by_contra hn
    push Not at hn
    have hz : (∑ c, C.col e c) = 0 := sum_eq_zero (fun c _ => Nat.eq_zero_of_le_zero (hn c))
    omega
  obtain ⟨c,hc⟩ := hPos
  exact ⟨c,hc,fun d hd => ((sum_le_one_iff.mp h.le) d c (mem_univ _) (mem_univ _)
    (Nat.ne_of_gt hd) (Nat.ne_of_gt hc)).1⟩

private theorem edge_of_positive_colour {k : ℕ}
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) (c : Fin k)
    {e : Sym2 (SharpnessVertex k)} (h : 0 < C.col e c) :
    e ∈ (sharpnessGraph k).edgeSet := by
  have he := h.trans_le (C.col_le_mult e c)
  by_contra hOut
  simpa [ofSimpleGraph,hOut] using he

private theorem find_external_for_clique {k : ℕ} (hk : 3 ≤ k) {i : Fin 4} {x : SharpnessVertex k}
    {e : Sym2 (SharpnessVertex k)} (hx : x ∈ cliqueVertices i) (he : x ∈ e)
    (hSupport : e ∈ (sharpnessGraph k).edgeSet) (hOut : ¬ e.toFinset ⊆ cliqueVertices i) :
    ∃ a : ExternalIndex k, externalEdge hk a = e := by
  induction e using Sym2.inductionOn with
  | hf v w =>
    rcases sharpness_edge_internal_or_external hk ((sharpnessGraph k).mem_edgeSet.mp hSupport) with hi | he'
    · obtain ⟨j,a,b,rfl,rfl⟩ := hi
      exact (hOut (clique_attachment_member hx he rfl)).elim
    · exact he'

private theorem find_external_for_center {k : ℕ} (hk : 3 ≤ k) {w : Pent}
    {e : Sym2 (SharpnessVertex k)} (he : Sum.inr w ∈ e) (hSupport : e ∈ (sharpnessGraph k).edgeSet) :
    ∃ a : ExternalIndex k, externalEdge hk a = e := by
  induction e using Sym2.inductionOn with
  | hf v u =>
    rcases sharpness_edge_internal_or_external hk ((sharpnessGraph k).mem_edgeSet.mp hSupport) with hi | he'
    · obtain ⟨j,a,b,rfl,rfl⟩ := hi
      rcases Sym2.mem_iff.mp he with h | h <;> cases h
    · exact he'

abbrev SelectedExternal {k : ℕ} (hk : 3 ≤ k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) (c : Fin k) :=
  {a : ExternalIndex k // 0 < C.col (externalEdge hk a) c}

/-- A restored color consists of its selected physical edges and
one virtual edge from the deleted outer vertex to the contracted
image of the unique missed vertex. -/
def restoredPetersenEnds {k : ℕ} (hk : 3 ≤ k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) (c : Fin k)
    (missing : SharpnessVertex k) : (SelectedExternal hk C c ⊕ Unit) → (Pent ⊕ Pent) × (Pent ⊕ Pent)
  | .inl a => Prod.map contractVertex contractVertex (externalEnds hk a.val)
  | .inr _ => (.inl 0,contractVertex missing)

private theorem chosen_misses {k : ℕ} (hk : 3 ≤ k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) (c : Fin k) :
    ∃! x, (C.colourGraph c).degree x = 0 := by
  obtain ⟨m,hm⟩ := card_eq_one.mp (sharpness_graph_colour_missing_one hk C c)
  refine ⟨m,?_,?_⟩
  · have hh : m ∈ C.missingSet univ c := hm.symm ▸ mem_singleton_self _
    exact (mem_filter.mp hh).2
  · intro v h
    have hh : v ∈ C.missingSet univ c := mem_filter.mpr ⟨mem_univ _,h⟩
    exact mem_singleton.mp (hm ▸ hh)

private theorem selected_touches_iff {k : ℕ} (hk : 3 ≤ k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) (c : Fin k)
    (m : SharpnessVertex k) (a : SelectedExternal hk C c) (v : Pent ⊕ Pent) :
    let p := restoredPetersenEnds hk C c m (.inl a)
    (p.1 = v ∨ p.2 = v) ↔ ∃ x : SharpnessVertex k, x ∈ externalEdge hk a.val ∧ contractVertex x = v := by
  intro p
  change (contractVertex (externalEnds hk a.val).1 = v ∨
    contractVertex (externalEnds hk a.val).2 = v) ↔ _
  simp only [externalEdge,Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  · rintro ⟨x,rfl | rfl,h⟩
    · exact Or.inl h
    · exact Or.inr h

/-- The missing vertex supplies precisely the attachment to the
deleted Petersen vertex. Every vertex of the restored color is
therefore covered by exactly one indexed edge. -/
theorem sharpness_restored_petersen_matching {k : ℕ} (hk : 3 ≤ k) (hOdd : Odd k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) (c : Fin k)
    (m : SharpnessVertex k) (hm : (C.colourGraph c).degree m = 0) :
    ∀ v : Pent ⊕ Pent, ∃! a, (restoredPetersenEnds hk C c m a).1 = v ∨
      (restoredPetersenEnds hk C c m a).2 = v := by
  have hMissUnique : ∀ x, (C.colourGraph c).degree x = 0 → x = m := by
    obtain ⟨z,_,hz⟩ := chosen_misses hk C c
    exact fun x hx => (hz x hx).trans (hz m hm).symm
  have hIndex : ∀ w : Pent, w = 0 ∨ ∃ i : Fin 4, w = cliqueCenter i := by decide
  let ends := restoredPetersenEnds hk C c m
  let touch (v : Pent ⊕ Pent) (a : SelectedExternal hk C c ⊕ Unit) := (ends a).1 = v ∨ (ends a).2 = v
  have hActualNoVirtual (a : SelectedExternal hk C c) (h : touch (contractVertex m) (.inl a)) : False := by
    obtain ⟨x,hx,hImage⟩ := (selected_touches_iff hk C c m a _).mp h
    cases hmType : m with
    | inl p =>
      have h₁ : m ∈ cliqueVertices p.1 := by rw [hmType]; exact (mem_cliqueVertices _ _ _).mpr rfl
      have h₂ : x ∈ cliqueVertices p.1 := (contract_mem_clique p.1 x).mp (hImage.trans (congrArg contractVertex hmType))
      have hZero := sharpness_clique_external_colour_of_ambient_missing hOdd C p.1 c h₁ h₂ hx hm
        (external_outside_clique hk a.val p.1)
      exact (Nat.ne_of_gt a.property) hZero
    | inr w =>
      have hxm : x = m := by
        rw [hmType] at hImage ⊢
        exact (contract_right w x).mp hImage
      subst x
      have hOne := (positive_colour_incidence C m c).mpr ⟨_,hx,a.property⟩
      omega
  have hActualUnique (a b : SelectedExternal hk C c) (v : Pent ⊕ Pent)
      (ha : touch v (.inl a)) (hb : touch v (.inl b)) : a = b := by
    obtain ⟨x,hxa,hx⟩ := (selected_touches_iff hk C c m a v).mp ha
    obtain ⟨y,hyb,hy⟩ := (selected_touches_iff hk C c m b v).mp hb
    apply Subtype.ext
    apply externalEnds_edge_injective hk
    rcases v with w | w
    · rcases hIndex w with rfl | ⟨i,rfl⟩
      · exact (contract_ne_deleted x hx).elim
      · exact sharpness_clique_external_colour_unique hOdd C i c
          ((contract_mem_clique i x).mp hx) ((contract_mem_clique i y).mp hy) hxa hyb
          a.property b.property (external_outside_clique hk a.val i) (external_outside_clique hk b.val i)
    · have hxy : x = y := ((contract_right w x).mp hx).trans ((contract_right w y).mp hy).symm
      subst y
      exact colour_incident_unique C c hxa hyb a.property b.property
  have hUnique (v : Pent ⊕ Pent) (a b : SelectedExternal hk C c ⊕ Unit)
      (ha : touch v a) (hb : touch v b) : a = b := by
    rcases a with a | ⟨⟩ <;> rcases b with b | ⟨⟩
    · exact congrArg Sum.inl (hActualUnique a b v ha hb)
    · change .inl (0 : Pent) = v ∨ contractVertex m = v at hb
      rcases hb with rfl | rfl
      · obtain ⟨x,_,hx⟩ := (selected_touches_iff hk C c m a _).mp ha
        exact (contract_ne_deleted x hx).elim
      · exact (hActualNoVirtual a ha).elim
    · change .inl (0 : Pent) = v ∨ contractVertex m = v at ha
      rcases ha with rfl | rfl
      · obtain ⟨x,_,hx⟩ := (selected_touches_iff hk C c m b _).mp hb
        exact (contract_ne_deleted x hx).elim
      · exact (hActualNoVirtual b hb).elim
    · rfl
  have hHas (v : Pent ⊕ Pent) : ∃ a, touch v a := by
    rcases v with w | w
    · rcases hIndex w with rfl | ⟨i,rfl⟩
      · exact ⟨.inr (),Or.inl rfl⟩
      · rcases sharpness_clique_has_colour_or_ambient_missing hOdd C i c with
          ⟨x,hx,e,he,hPos,hOut⟩ | ⟨x,hx,hZero⟩
        · obtain ⟨a,ha⟩ := find_external_for_clique hk hx he (edge_of_positive_colour C c hPos) hOut
          let ai : SelectedExternal hk C c := ⟨a,ha.symm ▸ hPos⟩
          exact ⟨.inl ai,(selected_touches_iff hk C c m ai _).mpr
            ⟨x,ha.symm ▸ he,(contract_mem_clique i x).mpr hx⟩⟩
        · have hxm := hMissUnique x hZero
          exact ⟨.inr (),Or.inr ((congrArg contractVertex hxm).symm.trans ((contract_mem_clique i x).mpr hx))⟩
    · let x : SharpnessVertex k := .inr w
      by_cases hx : (C.colourGraph c).degree x = 0
      · have hxm := hMissUnique x hx
        exact ⟨.inr (),Or.inr (congrArg contractVertex hxm).symm⟩
      · have hDeg := C.colourGraph_degree_le_one c x
        obtain ⟨e,he,hPos⟩ := (positive_colour_incidence C x c).mp (by omega)
        obtain ⟨a,ha⟩ := find_external_for_center hk he (edge_of_positive_colour C c hPos)
        let ai : SelectedExternal hk C c := ⟨a,ha.symm ▸ hPos⟩
        exact ⟨.inl ai,(selected_touches_iff hk C c m ai _).mpr ⟨x,ha.symm ▸ he,rfl⟩⟩
  intro v
  obtain ⟨a,ha⟩ := hHas v
  exact ⟨a,ha,fun b hb => hUnique v b a hb ha⟩

private def leftEnd {k : ℕ} (hk : 3 ≤ k) : SharpnessVertex k :=
  .inl (0,⟨0,by omega⟩)

private def rightEnd {k : ℕ} (hk : 3 ≤ k) : SharpnessVertex k :=
  .inl (3,⟨1,by omega⟩)

private theorem sharpness_missing_location {k : ℕ} (hk : 3 ≤ k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) (c : Fin k)
    {v : SharpnessVertex k} (hv : (C.colourGraph c).degree v = 0) :
    v = leftEnd hk ∨ v = rightEnd hk ∨ v = .inr 0 := by
  have hMissing : (C.missingPalette v).Nonempty := ⟨c,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have hPos := card_pos.mpr hMissing
  have hDef := C.missingPalette_card_add_degree v
  rw [MultiGraph.degree_ofSimpleGraph] at hDef
  have hLess : (sharpnessGraph k).degree v < k := by omega
  cases v with
  | inl p =>
    rcases p with ⟨i,j⟩
    rw [sharpness_clique_degree_exact hk] at hLess
    split at hLess
    next h =>
      rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · exact Or.inl (congrArg Sum.inl (Prod.ext (Fin.ext hi) (Fin.ext hj)))
      · exact Or.inr (Or.inl (congrArg Sum.inl (Prod.ext (Fin.ext hi) (Fin.ext hj))))
    next => omega
  | inr w =>
    have h : ∀ w : Pent, w = 0 ∨ ∃ i : Fin 4, w = cliqueCenter i := by decide
    rcases h w with rfl | ⟨i,rfl⟩
    · exact Or.inr (Or.inr rfl)
    · rw [sharpness_center_degree] at hLess
      omega

private theorem leftEnd_degree {k : ℕ} (hk : 3 ≤ k) :
    (sharpnessGraph k).degree (leftEnd hk) = k-1 := by
  unfold leftEnd
  rw [sharpness_clique_degree_exact hk,ite_eq_left (Or.inl ⟨rfl,rfl⟩)]

private theorem rightEnd_degree {k : ℕ} (hk : 3 ≤ k) :
    (sharpnessGraph k).degree (rightEnd hk) = k-1 := by
  unfold rightEnd
  rw [sharpness_clique_degree_exact hk,ite_eq_left (Or.inr ⟨rfl,rfl⟩)]

private theorem unique_colour_missing_at_degree_sub_one {k : ℕ} (hk : 3 ≤ k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) (v : SharpnessVertex k)
    (hv : (sharpnessGraph k).degree v = k-1) :
    ∃! c, (C.colourGraph c).degree v = 0 := by
  have h := C.missingPalette_card_add_degree v
  rw [MultiGraph.degree_ofSimpleGraph,hv] at h
  obtain ⟨c,hc⟩ := card_eq_one.mp (show (C.missingPalette v).card = 1 by omega)
  have hm : c ∈ C.missingPalette v := hc.symm ▸ mem_singleton_self c
  exact ⟨c,(mem_filter.mp hm).2,fun d hd =>
    mem_singleton.mp (hc ▸ (mem_filter.mpr ⟨mem_univ d,hd⟩ : d ∈ C.missingPalette v))⟩

private def linkKeyIndex (i : Fin 3) : Pent := cliqueCenter (linkLeft i)

private theorem linkKeyIndex_injective : Function.Injective linkKeyIndex := by decide

private theorem linkKeyIndex_not_terminal : ∀ i, linkKeyIndex i ≠ 0 ∧ linkKeyIndex i ≠ 4 := by decide

private theorem link_key_end (i : Fin 3) : cliqueCenter (linkRight i) = linkKeyIndex i + 1 := by
  fin_cases i <;> decide

private def restoredKey {k : ℕ} (hk : 3 ≤ k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k)
    (m : Fin k → SharpnessVertex k) (c : Fin k) (a : SelectedExternal hk C c ⊕ Unit) : Sym2 (Pent ⊕ Pent) :=
  s((restoredPetersenEnds hk C c (m c) a).1,(restoredPetersenEnds hk C c (m c) a).2)

private theorem restoredKey_link {k : ℕ} (hk : 3 ≤ k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k)
    (m : Fin k → SharpnessVertex k) (c : Fin k) (i : Fin 3)
    (h : 0 < C.col (externalEdge hk (.inl i)) c) :
    restoredKey hk C m c (.inl ⟨.inl i,h⟩) = outerKey (linkKeyIndex i) := by
  change s((Sum.inl (linkKeyIndex i) : Pent ⊕ Pent),Sum.inl (cliqueCenter (linkRight i))) = _
  rw [link_key_end]
  rfl

private theorem restoredKey_left {k : ℕ} (hk : 3 ≤ k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k)
    (m : Fin k → SharpnessVertex k) (c : Fin k) (h : m c = leftEnd hk) :
    restoredKey hk C m c (.inr ()) = outerKey 0 := by
  unfold restoredKey restoredPetersenEnds
  rw [h]
  rfl

private theorem restoredKey_right {k : ℕ} (hk : 3 ≤ k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k)
    (m : Fin k → SharpnessVertex k) (c : Fin k) (h : m c = rightEnd hk) :
    restoredKey hk C m c (.inr ()) = outerKey 4 := by
  unfold restoredKey restoredPetersenEnds
  rw [h]
  exact Sym2.eq_swap

private theorem restoredKey_center {k : ℕ} (hk : 3 ≤ k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k)
    (m : Fin k → SharpnessVertex k) (c : Fin k) (h : m c = .inr 0) :
    restoredKey hk C m c (.inr ()) = spokeKey 0 := by
  unfold restoredKey restoredPetersenEnds
  rw [h]
  rfl

set_option maxHeartbeats 800000 in
/-- The simple graph in Proposition 6.1 has no proper (k)-edge
coloring. Restoring the deleted vertex after contracting its cliques
would color both Petersen pentagons by perfect matchings. -/
theorem sharpnessGraph_not_edgeColorable {k : ℕ} (hk : 3 ≤ k) (hOdd : Odd k) :
    ¬ (sharpnessGraph k).EdgeColorable k := by
  intro h
  obtain ⟨C⟩ := ofSimpleGraph_colouring (sharpnessGraph k) k h
  let m (c : Fin k) : SharpnessVertex k := (chosen_misses hk C c).choose
  have hm (c : Fin k) : (C.colourGraph c).degree (m c) = 0 := (chosen_misses hk C c).choose_spec.1
  have hmUnique (c : Fin k) {v : SharpnessVertex k} (hv : (C.colourGraph c).degree v = 0) :
      m c = v := ((chosen_misses hk C c).choose_spec.2 v hv).symm
  let edge := restoredKey hk C m
  have hPerfect (c : Fin k) (v : Pent ⊕ Pent) : ∃! a, v ∈ edge c a := by
    obtain ⟨a,ha,hUnique⟩ := sharpness_restored_petersen_matching hk hOdd C c (m c) (hm c) v
    have hTouch (a : SelectedExternal hk C c ⊕ Unit) :
        v ∈ edge c a ↔ (restoredPetersenEnds hk C c (m c) a).1 = v ∨
          (restoredPetersenEnds hk C c (m c) a).2 = v := by
      exact Sym2.mem_iff.trans (or_congr eq_comm eq_comm)
    exact ⟨a,(hTouch a).mpr ha,fun b hb => hUnique b ((hTouch b).mp hb)⟩
  have hVirtual (c : Fin k) :
      (m c = leftEnd hk ∧ edge c (.inr ()) = outerKey 0) ∨
      (m c = rightEnd hk ∧ edge c (.inr ()) = outerKey 4) ∨
      (m c = .inr 0 ∧ edge c (.inr ()) = spokeKey 0) := by
    rcases sharpness_missing_location hk C c (hm c) with h | h | h
    · exact Or.inl ⟨h,restoredKey_left hk C m c h⟩
    · exact Or.inr (Or.inl ⟨h,restoredKey_right hk C m c h⟩)
    · exact Or.inr (Or.inr ⟨h,restoredKey_center hk C m c h⟩)
  have hShape (c : Fin k) (a : SelectedExternal hk C c ⊕ Unit) :
      (∃ i, edge c a = outerKey i) ∨ (∃ i, edge c a = innerKey i) ∨ (∃ i, edge c a = spokeKey i) := by
    rcases a with ⟨a,ha⟩ | ⟨⟩
    · rcases a with i | (i | ⟨i,j⟩)
      · exact Or.inl ⟨linkKeyIndex i,restoredKey_link hk C m c i ha⟩
      · exact Or.inr (Or.inl ⟨i,rfl⟩)
      · exact Or.inr (Or.inr ⟨cliqueCenter i,rfl⟩)
    · rcases hVirtual c with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
      · exact Or.inl ⟨0,h⟩
      · exact Or.inl ⟨4,h⟩
      · exact Or.inr (Or.inr ⟨0,h⟩)
  have hOuter (i : Pent) (c : Fin k) : (∃ a, edge c a = outerKey i) ↔
      (i = 0 ∧ (C.colourGraph c).degree (leftEnd hk) = 0) ∨
      (i = 4 ∧ (C.colourGraph c).degree (rightEnd hk) = 0) ∨
      (∃ j : Fin 3, i = linkKeyIndex j ∧ 0 < C.col (externalEdge hk (.inl j)) c) := by
    constructor
    · rintro ⟨⟨a,ha⟩ | ⟨⟩,hKey⟩
      · rcases a with j | (j | ⟨j,p⟩)
        · have hEq := (restoredKey_link hk C m c j ha).symm.trans hKey
          exact Or.inr (Or.inr ⟨j,(outer_key_injective hEq).symm,ha⟩)
        · exact (outer_ne_inner i j hKey.symm).elim
        · exact (outer_ne_spoke i (cliqueCenter j) hKey.symm).elim
      · rcases hVirtual c with ⟨hMiss,hVirtualKey⟩ | ⟨hMiss,hVirtualKey⟩ | ⟨_,hVirtualKey⟩
        · exact Or.inl ⟨outer_key_injective (hKey.symm.trans hVirtualKey),hMiss ▸ hm c⟩
        · exact Or.inr (Or.inl ⟨outer_key_injective (hKey.symm.trans hVirtualKey),hMiss ▸ hm c⟩)
        · exact (outer_ne_spoke i 0 (hKey.symm.trans hVirtualKey)).elim
    · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨j,rfl,h⟩)
      · exact ⟨.inr (),restoredKey_left hk C m c (hmUnique c h)⟩
      · exact ⟨.inr (),restoredKey_right hk C m c (hmUnique c h)⟩
      · exact ⟨.inl ⟨.inl j,h⟩,restoredKey_link hk C m c j h⟩
  have hInner (i : Pent) (c : Fin k) :
      (∃ a, edge c a = innerKey i) ↔ 0 < C.col (externalEdge hk (.inr (.inl i))) c := by
    constructor
    · rintro ⟨⟨a,ha⟩ | ⟨⟩,hKey⟩
      · rcases a with j | (j | ⟨j,p⟩)
        · exact (outer_ne_inner (linkKeyIndex j) i ((restoredKey_link hk C m c j ha).symm.trans hKey)).elim
        · have hEq : innerKey j = innerKey i := hKey
          have hj := inner_key_injective hEq
          exact hj ▸ ha
        · exact (inner_ne_spoke i (cliqueCenter j) hKey.symm).elim
      · rcases hVirtual c with ⟨_,hVirtualKey⟩ | ⟨_,hVirtualKey⟩ | ⟨_,hVirtualKey⟩
        · exact (outer_ne_inner 0 i (hVirtualKey.symm.trans hKey)).elim
        · exact (outer_ne_inner 4 i (hVirtualKey.symm.trans hKey)).elim
        · exact (inner_ne_spoke i 0 (hKey.symm.trans hVirtualKey)).elim
    · exact fun h => ⟨.inl ⟨.inr (.inl i),h⟩,rfl⟩
  have hPhysical (a : ExternalIndex k) : ∃! c, 0 < C.col (externalEdge hk a) c :=
    exists_edge_colour_incidence C ((sharpnessGraph k).mem_edgeSet.mpr (externalEnds_adj hk a))
  apply petersen_matching_obstruction edge hShape hPerfect
  · intro i
    have hCases : ∀ i : Pent, i = 0 ∨ i = 4 ∨ ∃ j : Fin 3, i = linkKeyIndex j := by decide
    rcases hCases i with rfl | rfl | ⟨j,rfl⟩
    · obtain ⟨c,hc,hU⟩ := unique_colour_missing_at_degree_sub_one hk C (leftEnd hk) (leftEnd_degree hk)
      refine ⟨c,(hOuter 0 c).mpr (Or.inl ⟨rfl,hc⟩),?_⟩
      intro d hd
      rcases (hOuter 0 d).mp hd with ⟨_,h⟩ | ⟨h,_⟩ | ⟨j,h,_⟩
      · exact hU d h
      · exact ((by decide : (0 : Pent) ≠ 4) h).elim
      · exact ((linkKeyIndex_not_terminal j).1 h.symm).elim
    · obtain ⟨c,hc,hU⟩ := unique_colour_missing_at_degree_sub_one hk C (rightEnd hk) (rightEnd_degree hk)
      refine ⟨c,(hOuter 4 c).mpr (Or.inr (Or.inl ⟨rfl,hc⟩)),?_⟩
      intro d hd
      rcases (hOuter 4 d).mp hd with ⟨h,_⟩ | ⟨_,h⟩ | ⟨j,h,_⟩
      · exact ((by decide : (4 : Pent) ≠ 0) h).elim
      · exact hU d h
      · exact ((linkKeyIndex_not_terminal j).2 h.symm).elim
    · obtain ⟨c,hc,hU⟩ := hPhysical (.inl j)
      refine ⟨c,(hOuter (linkKeyIndex j) c).mpr (Or.inr (Or.inr ⟨j,rfl,hc⟩)),?_⟩
      intro d hd
      rcases (hOuter (linkKeyIndex j) d).mp hd with ⟨h,_⟩ | ⟨h,_⟩ | ⟨i,h,hPos⟩
      · exact ((linkKeyIndex_not_terminal j).1 h).elim
      · exact ((linkKeyIndex_not_terminal j).2 h).elim
      · have he := linkKeyIndex_injective h
        exact hU d (he.symm ▸ hPos)
  · intro i
    obtain ⟨c,hc,hU⟩ := hPhysical (.inr (.inl i))
    exact ⟨c,(hInner i c).mpr hc,fun d hd => hU d ((hInner i d).mp hd)⟩

end OverfullWork.ChenShan.PetersenSharpness
