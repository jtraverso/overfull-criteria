module

public import OverfullWork.ChenShanDiamondConstantHub

@[expose] public section

namespace OverfullWork.ChenShan
namespace K4DegreeFour

open Finset SimpleGraph ShannonColouring

/-- Four single edges and two doubled opposite edges. -/
def ends (e : Fin 8) : Fin 4 × Fin 4 :=
  ![(0,1),(0,1),(2,3),(2,3),(0,2),(0,3),(1,2),(1,3)] e

/-- The four edge copies at each vertex, in the order used by the
three local pairings of their incidence labels. -/
def incidentCopy (v : Fin 4) : Fin 4 → Fin 8 :=
  ![![0,1,4,5], ![0,1,6,7], ![2,3,4,6], ![2,3,5,7]] v

private def incident (v : Fin 4) (e : Fin 8) : Prop :=
  (ends e).1 = v ∨ (ends e).2 = v

private theorem incidentCopy_injective (v : Fin 4) : Function.Injective (incidentCopy v) := by
  have h : ∀ v i j, incidentCopy v i = incidentCopy v j → i = j := by decide
  exact h v

private theorem incidentCopy_covers :
    ∀ v e, incident v e ↔ ∃ j, incidentCopy v j = e := by
  unfold incident
  decide

private def block (p : Fin 3) (i : Fin 4) : Bool :=
  !(decide (i.val = 0 ∨ i.val = p.val + 1))

private def plan : Fin 9 → List (Finset (Fin 8)) :=
  ![[{0,1},{2,3},{4,5,6,7}],
    [{0,2,4,7},{1,3,5,6}],
    [{0,2,5,6},{1,3,4,7}],
    [{0,1},{2,4,5},{3,6,7}],
    [{0,4,6},{1,5,7},{2,3}],
    [{0,1},{2,6,7},{3,4,5}],
    [{0,5,7},{1,4,6},{2,3}],
    [{0,3,4,7},{1,2,5,6}],
    [{0,3,5,6},{1,2,4,7}]]

private def localDegree (C : Finset (Fin 8)) (v : Fin 4) : ℕ :=
  (C.filter (fun e => (ends e).1 = v ∨ (ends e).2 = v)).card

private def joined (C : Finset (Fin 8)) (v w : Fin 4) : Prop :=
  v ≠ w ∧ ∃ e ∈ C, ends e = (v,w) ∨ ends e = (w,v)

private def validCircuit (C : Finset (Fin 8)) : Prop :=
  C.Nonempty ∧ (∀ v, localDegree C v ≠ 0 → localDegree C v = 2) ∧
    ∀ v w, localDegree C v ≠ 0 → localDegree C w ≠ 0 →
      v = w ∨ joined C v w ∨ ∃ x, joined C v x ∧ joined C x w

private def respectsBlocks (p : Fin 4 → Fin 3) (C : Finset (Fin 8)) : Prop :=
  ∀ v i j, i ≠ j → incidentCopy v i ∈ C → incidentCopy v j ∈ C → block (p v) i ≠ block (p v) j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem certificate :
    (∀ n (i : Fin (plan n).length), validCircuit ((plan n).get i)) ∧
    (∀ n (e : Fin 8), ∃ i : Fin (plan n).length, e ∈ (plan n).get i) ∧
    (∀ n (e : Fin 8) (i j : Fin (plan n).length), e ∈ (plan n).get i → e ∈ (plan n).get j → i = j) ∧
    (∀ p : Fin 4 → Fin 3, ∃ n, ∀ i : Fin (plan n).length, respectsBlocks p ((plan n).get i)) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold validCircuit localDegree joined
    set_option synthInstance.maxSize 2048 in
    decide
  · decide
  · decide
  · unfold respectsBlocks
    decide

private theorem circuit_of_valid (C : Finset (Fin 8)) (h : validCircuit C) :
    IsQuotientCircuit ends C := by
  classical
  have hDegree (v : Fin 4) : (quotientIncidences ends C v).card = localDegree C v := by
    congr 1
    ext e
    exact Iff.trans (by exact mem_filter) (Iff.symm (by exact mem_filter))
  have hAdj (v w : Fin 4) (hv : joined C v w) : (quotientCopySupport ends C).Adj v w := by
    obtain ⟨hne,e,he,hvw | hwv⟩ := hv
    · rw [quotientCopySupport,fromEdgeSet_adj]
      exact ⟨⟨e,he,by rw [hvw]⟩,hne⟩
    · rw [quotientCopySupport,fromEdgeSet_adj]
      exact ⟨⟨e,he,by rw [hwv,Sym2.eq_swap]⟩,hne⟩
  refine ⟨h.1,?_,?_⟩
  · intro v hv
    rw [hDegree]
    exact h.2.1 v (hDegree v ▸ (card_pos.mpr hv).ne')
  · intro v w hv hw
    rcases h.2.2 v w (hDegree v ▸ (card_pos.mpr hv).ne') (hDegree w ▸ (card_pos.mpr hw).ne') with
      rfl | he | ⟨x,hx,hy⟩
    · exact SimpleGraph.Reachable.rfl
    · exact (hAdj _ _ he).reachable
    · exact (hAdj _ _ hx).reachable.trans (hAdj _ _ hy).reachable

private def equalCode (b : Fin 6 → Bool) (i j : Fin 4) : Bool :=
  if i = j then true else
    let lo := min i.val j.val
    let hi := max i.val j.val
    b (if lo = 0 then ⟨hi - 1, by omega⟩ else if lo = 1 then ⟨hi + 1, by omega⟩ else 5)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem pairing_certificate :
    ∀ b : Fin 6 → Bool,
      (∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → equalCode b i j = true → equalCode b i k = false) →
      ∃ p : Fin 3, ∀ i j : Fin 4, equalCode b i j = true → block p i = block p j := by
  decide

private theorem exists_completing_pairing {L : Type*} (f : Fin 4 → L)
    (hNoTriple : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → f i = f j → f i ≠ f k) :
    ∃ p : Fin 3, ∀ i j : Fin 4, f i = f j → block p i = block p j := by
  classical
  let b : Fin 6 → Bool := ![decide (f 0 = f 1),decide (f 0 = f 2),decide (f 0 = f 3),
    decide (f 1 = f 2),decide (f 1 = f 3),decide (f 2 = f 3)]
  have heq (i j : Fin 4) : equalCode b i j = true ↔ f i = f j := by
    fin_cases i <;> fin_cases j <;> simp [equalCode,b] <;> exact eq_comm
  obtain ⟨p,hp⟩ := pairing_certificate b (fun i j k hij hik hjk he =>
    Bool.eq_false_iff.mpr (fun hk => hNoTriple i j k hij hik hjk ((heq _ _).mp he) ((heq _ _).mp hk)))
  exact ⟨p,fun i j he => hp i j ((heq _ _).mpr he)⟩

/-- The complete, degree-four support in canonical coordinates.
At every vertex the four incident copies have no class of size three.
Each output circuit uses the original edge copies. -/
theorem exists_compatible_decomposition {L : Type*} (label : Fin 4 → Fin 8 → L)
    (hNoTriple : ∀ v i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      label v (incidentCopy v i) = label v (incidentCopy v j) →
      label v (incidentCopy v i) ≠ label v (incidentCopy v k)) :
    ∃ (k : ℕ) (C : Fin k → Finset (Fin 8)),
      (∀ i, IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e, ∃! i, e ∈ C i) := by
  classical
  choose p hp using fun v => exists_completing_pairing (label v ∘ incidentCopy v) (hNoTriple v)
  obtain ⟨n,hn⟩ := certificate.2.2.2 p
  refine ⟨(plan n).length,(plan n).get,?_,?_⟩
  · intro i
    refine ⟨circuit_of_valid _ (certificate.1 n i),?_⟩
    intro v e e' he he' heq
    obtain ⟨ie,heq₁⟩ := (incidentCopy_covers v e).mp (mem_filter.mp he).2
    obtain ⟨je,heq₂⟩ := (incidentCopy_covers v e').mp (mem_filter.mp he').2
    subst e
    subst e'
    by_contra hne
    exact hn i v ie je (fun h => hne (congrArg (incidentCopy v) h))
      (mem_filter.mp he).1 (mem_filter.mp he').1 (hp v ie je heq)
  · intro e
    obtain ⟨i,hi⟩ := certificate.2.1 n e
    exact ⟨i,hi,fun j hj => certificate.2.2.1 n e j i hj hi⟩

/-- The singleton cut inequalities imply exactly the no-triple condition
needed by the finite certificate. -/
theorem exists_compatible_decomposition_of_admissible {L : Type*} (label : Fin 4 → Fin 8 → L)
    (hAdm : CutAdmissible ends label univ) :
    ∃ (k : ℕ) (C : Fin k → Finset (Fin 8)),
      (∀ i, IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e, ∃! i, e ∈ C i) := by
  classical
  apply exists_compatible_decomposition label
  intro v i j k hij hik hjk heq heq'
  have hloops : ∀ e : Fin 8, (ends e).1 ≠ (ends e).2 := by decide
  have hInc (e : Fin 8) :
      e ∈ crossingCopies ends univ {v} ↔ Incident ends e v := by
    rw [crossingCopies_singleton_eq_incident ends _ _ (fun e _ => hloops e)]
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hCount (v : Fin 4) : localDegree univ v = 4 := by
    unfold localDegree
    decide +revert
  have hCross : (crossingCopies ends univ {v}).card = 4 := by
    calc
      _ = localDegree univ v := by
        congr 1
        ext e
        exact (hInc e).trans ⟨fun h => mem_filter.mpr ⟨mem_univ _,h⟩,fun h => (mem_filter.mp h).2⟩
      _ = 4 := hCount v
  let T := classCutCopies ends label univ {v} v (label v (incidentCopy v i))
  have hClass (t : Fin 4) (ht : label v (incidentCopy v t) = label v (incidentCopy v i)) :
      incidentCopy v t ∈ T := by
    have hInc' := (incidentCopy_covers v _).mpr ⟨t,rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(hInc _).mpr hInc',hInc'⟩,ht⟩
  have hSub : ({incidentCopy v i,incidentCopy v j,incidentCopy v k} : Finset (Fin 8)) ⊆ T := by
    intro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hClass _ rfl
    · exact hClass _ heq.symm
    · exact hClass _ heq'.symm
  have hInj := incidentCopy_injective v
  have h₁ : incidentCopy v i ≠ incidentCopy v j := fun h => hij (hInj h)
  have h₂ : incidentCopy v i ≠ incidentCopy v k := fun h => hik (hInj h)
  have h₃ : incidentCopy v j ≠ incidentCopy v k := fun h => hjk (hInj h)
  have hCards := card_le_card hSub
  rw [card_insert_of_notMem (by simp [h₁,h₂]),card_pair h₃] at hCards
  have hA : 2 * T.card ≤ 4 := hCross ▸ hAdm {v} v (label v (incidentCopy v i))
  omega

end K4DegreeFour
open Finset SimpleGraph ShannonColouring

open scoped Classical

private theorem complete_four_incidence_count {E : Type*} (ends : E → Fin 4 × Fin 4)
    (F : Finset E) (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) (v : Fin 4) :
    (quotientIncidences ends F v).card =
      ∑ w ∈ (univ.erase v), (parallelBundle ends F v w).card := by
  have hStar : quotientIncidences ends F v =
      (univ.erase v).biUnion (fun w => parallelBundle ends F v w) := by
    ext e
    constructor
    · intro he
      obtain ⟨heF,ha | hb⟩ := mem_filter.mp he
      · refine mem_biUnion.mpr ⟨(ends e).2,mem_erase.mpr ⟨?_,mem_univ _⟩,
            (mem_parallelBundle ends F _ _ e).mpr ⟨heF,Or.inl (Prod.ext ha rfl)⟩⟩
        exact fun hn => hLoop e heF (ha.trans hn.symm)
      · refine mem_biUnion.mpr ⟨(ends e).1,mem_erase.mpr ⟨?_,mem_univ _⟩,
            (mem_parallelBundle ends F _ _ e).mpr ⟨heF,Or.inr (Prod.ext rfl hb)⟩⟩
        exact fun hn => hLoop e heF (hn.trans hb.symm)
    · intro he
      obtain ⟨w,_,hw⟩ := mem_biUnion.mp he
      exact mem_filter.mpr ⟨((mem_parallelBundle ends F _ _ e).mp hw).1,
        (bundle_incident ends F v w e hw v).mpr (Or.inl rfl)⟩
  rw [hStar, card_biUnion]
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro e he hf
  rcases ((mem_parallelBundle ends F _ _ e).mp he).2 with hea | hea <;>
    rcases ((mem_parallelBundle ends F _ _ e).mp hf).2 with heb | heb
  · exact hab (congrArg Prod.snd (hea.symm.trans heb))
  · exact (mem_erase.mp ha).1 (congrArg Prod.snd (hea.symm.trans heb))
  · exact (mem_erase.mp ha).1 (congrArg Prod.fst (hea.symm.trans heb))
  · exact hab (congrArg Prod.fst (hea.symm.trans heb))

/-- On complete four-vertex support with even degrees at most four, the
six bundle sizes are one plus the indicator of one of the three perfect
matchings. The coordinates record opposite pairs together. -/
theorem complete_four_degree_four_bundle_profile {E : Type*} (ends : E → Fin 4 × Fin 4)
    (F : Finset E) (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hSupport : ∀ v w : Fin 4, v ≠ w → (parallelBundle ends F v w).Nonempty)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hFour : ∀ v, (quotientIncidences ends F v).card ≤ 4) :
    let m (v w : Fin 4) := (parallelBundle ends F v w).card
    m 0 1 = m 2 3 ∧ m 0 2 = m 1 3 ∧ m 0 3 = m 1 2 ∧
      ((m 0 1 = 2 ∧ m 0 2 = 1 ∧ m 0 3 = 1) ∨
       (m 0 1 = 1 ∧ m 0 2 = 2 ∧ m 0 3 = 1) ∨ (m 0 1 = 1 ∧ m 0 2 = 1 ∧ m 0 3 = 2)) := by
  intro m
  have p (v w : Fin 4) (h : v ≠ w) : 0 < m v w := card_pos.mpr (hSupport v w h)
  have hSym (v w : Fin 4) : m v w = m w v := congrArg card (parallelBundle_comm ends F v w)
  let d (v : Fin 4) := (quotientIncidences ends F v).card
  have c := complete_four_incidence_count ends F hLoop
  have c₀ : d 0 = m 0 1 + m 0 2 + m 0 3 := by
    have he : (univ : Finset (Fin 4)).erase 0 = {1,2,3} := by decide
    have h := c 0
    rw [he] at h
    simpa [m,d,Finset.sum_insert,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  have c₁ : d 1 = m 0 1 + m 1 2 + m 1 3 := by
    have he : (univ : Finset (Fin 4)).erase 1 = {0,2,3} := by decide
    have h := c 1
    rw [he] at h
    have hs := hSym 1 0
    change (parallelBundle ends F 1 0).card = (parallelBundle ends F 0 1).card at hs
    simpa [m,d,hs,Finset.sum_insert,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  have c₂ : d 2 = m 0 2 + m 1 2 + m 2 3 := by
    have he : (univ : Finset (Fin 4)).erase 2 = {0,1,3} := by decide
    have h := c 2
    rw [he] at h
    have h₀ := hSym 2 0
    have h₁ := hSym 2 1
    dsimp only [m] at h₀ h₁
    simpa [m,d,h₀,h₁,Finset.sum_insert,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  have c₃ : d 3 = m 0 3 + m 1 3 + m 2 3 := by
    have he : (univ : Finset (Fin 4)).erase 3 = {0,1,2} := by decide
    have h := c 3
    rw [he] at h
    have h₀ := hSym 3 0
    have h₁ := hSym 3 1
    have h₂ := hSym 3 2
    dsimp only [m] at h₀ h₁ h₂
    simpa [m,d,h₀,h₁,h₂,Finset.sum_insert,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  have hParity (v : Fin 4) : d v % 2 = 0 := Nat.even_iff.mp (hEven v)
  have hCap (v : Fin 4) : d v ≤ 4 := hFour v
  have p₀₁ := p 0 1 (by decide)
  have p₀₂ := p 0 2 (by decide)
  have p₀₃ := p 0 3 (by decide)
  have p₁₂ := p 1 2 (by decide)
  have p₁₃ := p 1 3 (by decide)
  have p₂₃ := p 2 3 (by decide)
  have d₀ : d 0 = 4 := by have := hParity 0; have := hCap 0; omega
  have d₁ : d 1 = 4 := by have := hParity 1; have := hCap 1; omega
  have d₂ : d 2 = 4 := by have := hParity 2; have := hCap 2; omega
  have d₃ : d 3 = 4 := by have := hParity 3; have := hCap 3; omega
  omega

/-- Transfer the canonical degree-four certificate to actual edge copies
and arbitrary names for the four quotient vertices. -/
theorem exists_compatible_decomposition_of_k4_degree_four_coordinates
    {E L : Type*} (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (F : Finset E) (hAdm : CutAdmissible ends label F)
    (hFour : ∀ v, (quotientIncidences ends F v).card ≤ 4)
    (π : Equiv.Perm (Fin 4)) (φ : Fin 8 ≃ ↥F)
    (hEnds : ∀ e, let P := K4DegreeFour.ends e
      ends (φ e).val = (π P.1, π P.2) ∨ ends (φ e).val = (π P.2, π P.1)) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  let γ : Fin 8 ↪ E := φ.toEmbedding.trans (Function.Embedding.subtype (· ∈ F))
  let K := K4DegreeFour.ends
  let ℓ (v : Fin 4) (e : Fin 8) := label (π v) (γ e)
  have hEnds' (e : Fin 8) :
      ends (γ e) = (π (K e).1,π (K e).2) ∨ ends (γ e) = (π (K e).2,π (K e).1) := hEnds e
  have hIncident (e : Fin 8) (v : Fin 4) : Incident ends (γ e) (π v) ↔ Incident K e v := by
    rcases hEnds' e with h | h <;> simp [Incident,h,π.injective.eq_iff,or_comm]
  have hNoLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2 := by
    have hK : ∀ e : Fin 8, (K4DegreeFour.ends e).1 ≠ (K4DegreeFour.ends e).2 := by decide
    intro e he
    obtain ⟨c,hc⟩ := φ.surjective ⟨e,he⟩
    have hγ : γ c = e := congrArg Subtype.val hc
    rw [← hγ]
    rcases hEnds' c with h | h
    · simpa [h,π.injective.eq_iff] using hK c
    · simpa [h,π.injective.eq_iff] using (hK c).symm
  have hNoTriple (v i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ℓ v (K4DegreeFour.incidentCopy v i) = ℓ v (K4DegreeFour.incidentCopy v j) →
      ℓ v (K4DegreeFour.incidentCopy v i) ≠ ℓ v (K4DegreeFour.incidentCopy v k) := by
    intro hEq hEq'
    let g (b : Fin 4) := γ (K4DegreeFour.incidentCopy v b)
    have hG : Function.Injective g := γ.injective.comp (K4DegreeFour.incidentCopy_injective v)
    let T := classCutCopies ends label F {π v} (π v) (label (π v) (g i))
    have hMem (b : Fin 4) (hb : label (π v) (g b) = label (π v) (g i)) : g b ∈ T := by
      have he : Incident ends (g b) (π v) := (hIncident _ _).mpr
        ((K4DegreeFour.incidentCopy_covers v _).mpr ⟨b,rfl⟩)
      have hc : g b ∈ crossingCopies ends F {π v} := by
        rw [crossingCopies_singleton_eq_incident ends F _ hNoLoop]
        exact mem_filter.mpr ⟨(φ (K4DegreeFour.incidentCopy v b)).property,he⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,he⟩,hb⟩
    have hSub : ({g i,g j,g k} : Finset E) ⊆ T := by
      intro e he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hMem _ rfl
      · exact hMem _ hEq.symm
      · exact hMem _ hEq'.symm
    have hCards := card_le_card hSub
    have h₁ : g i ≠ g j := fun he => hij (hG he)
    have h₂ : g i ≠ g k := fun he => hik (hG he)
    have h₃ : g j ≠ g k := fun he => hjk (hG he)
    rw [card_insert_of_notMem (by simp [h₁,h₂]),card_pair h₃] at hCards
    have hBound : 2 * T.card ≤ (crossingCopies ends F {π v}).card := hAdm _ _ _
    rw [crossingCopies_singleton_eq_incident ends F _ hNoLoop] at hBound
    have := hFour (π v)
    omega
  obtain ⟨k,C,hC,hCover⟩ := K4DegreeFour.exists_compatible_decomposition ℓ hNoTriple
  have hMap (A : Finset (Fin 8)) (v : Fin 4) :
      quotientIncidences ends (A.map γ) (π v) = (quotientIncidences K A v).map γ := by
    unfold quotientIncidences
    rw [filter_map]
    exact congrArg (fun B : Finset (Fin 8) => B.map γ)
      (filter_congr (fun e _ => hIncident e v))
  let hHom (A : Finset (Fin 8)) :
      quotientCopySupport K A →g quotientCopySupport ends (A.map γ) := by
    refine ⟨π, ?_⟩
    intro a b hab
    rw [quotientCopySupport,fromEdgeSet_adj] at hab ⊢
    obtain ⟨⟨e,he,hEq⟩,hne⟩ := hab
    have hPair : K e = (a,b) ∨ K e = (b,a) :=
      (Sym2.mk_eq_mk_iff (p := K e) (q := (a,b))).mp hEq
    refine ⟨⟨γ e,mem_map.mpr ⟨e,he,rfl⟩,?_⟩,fun h => hne (π.injective h)⟩
    rcases hPair with hh | hh <;> rcases hEnds' e with h | h <;> rw [h,hh] <;>
      first | rfl | exact Sym2.eq_swap
  refine ⟨k,fun i => (C i).map γ,?_,?_⟩
  · intro i
    refine ⟨?_,?_,?_⟩
    · intro e he
      obtain ⟨c,_,rfl⟩ := mem_map.mp he
      exact (φ c).property
    · obtain ⟨hNon,hDegree,hReach⟩ := (hC i).1
      refine ⟨hNon.map,?_,?_⟩
      · intro v hv
        obtain ⟨w,rfl⟩ := π.surjective v
        rw [hMap] at hv ⊢
        rw [card_map]
        exact hDegree w (by simpa using hv)
      · intro v w hv hw
        obtain ⟨a,rfl⟩ := π.surjective v
        obtain ⟨b,rfl⟩ := π.surjective w
        rw [hMap] at hv hw
        exact (hReach _ _ (by simpa using hv) (by simpa using hw)).map (hHom _)
    · intro v e f he hf hEq
      obtain ⟨w,rfl⟩ := π.surjective v
      rw [hMap] at he hf
      obtain ⟨e',he',rfl⟩ := mem_map.mp he
      obtain ⟨f',hf',rfl⟩ := mem_map.mp hf
      exact congrArg γ ((hC i).2 _ _ _ he' hf' hEq)
  · intro e he
    obtain ⟨c,hc⟩ := φ.surjective ⟨e,he⟩
    have hγ : γ c = e := congrArg Subtype.val hc
    rw [← hγ]
    simpa only [mem_map,γ.injective.eq_iff,exists_eq_right] using hCover c

private def completeFourPair (i : Fin 6) : Fin 4 × Fin 4 :=
  ![(0,1),(2,3),(0,2),(0,3),(1,2),(1,3)] i

private def completeFourIndex (i : Fin 8) : Fin 6 := ![0,0,1,1,2,3,4,5] i

private def completeFourWeight (i : Fin 6) : ℕ := ![2,2,1,1,1,1] i

private theorem completeFourPair_covers : ∀ v w : Fin 4, v ≠ w →
    ∃ a, (v,w) = completeFourPair a ∨ (v,w) = (completeFourPair a).swap := by decide

private theorem completeFourPair_unique : ∀ a b : Fin 6,
    completeFourPair a = completeFourPair b ∨ completeFourPair a = (completeFourPair b).swap → a = b := by decide

private theorem exists_k4_degree_four_coordinates
    {E : Type*} (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (π : Equiv.Perm (Fin 4))
    (hCard : ∀ a, let P := completeFourPair a
      (parallelBundle ends F (π P.1) (π P.2)).card = completeFourWeight a) :
    ∃ φ : Fin 8 ≃ ↥F, ∀ e, let P := K4DegreeFour.ends e
      ends (φ e).val = (π P.1,π P.2) ∨ ends (φ e).val = (π P.2,π P.1) := by
  let B (a : Fin 6) :=
    parallelBundle ends F (π (completeFourPair a).1) (π (completeFourPair a).2)
  have hSlots : ∀ a, ((univ : Finset (Fin 8)).filter (fun i => completeFourIndex i = a)).card =
      completeFourWeight a := by decide
  let β (a : Fin 6) : {i // completeFourIndex i = a} ≃ ↥(B a) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_coe,hSlots]; exact (hCard a).symm)
  let tag (a : Fin 6) (e : ↥(B a)) : ↥F := ⟨e.val,((mem_parallelBundle ends F _ _ e.val).mp e.property).1⟩
  let collapse (s : (a : Fin 6) × ↥(B a)) : ↥F := tag s.1 s.2
  have hBij : Function.Bijective collapse := by
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ he
      have he' : x.val = y.val := congrArg Subtype.val he
      have ha := ((mem_parallelBundle ends F _ _ x.val).mp x.property).2
      have hb := ((mem_parallelBundle ends F _ _ y.val).mp y.property).2
      rw [← he'] at hb
      have hab : a = b := by
        apply completeFourPair_unique
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inl (Prod.ext (π.injective (congrArg Prod.fst (ha.symm.trans hb)))
            (π.injective (congrArg Prod.snd (ha.symm.trans hb))))
        · exact Or.inr (Prod.ext (π.injective (congrArg Prod.fst (ha.symm.trans hb)))
            (π.injective (congrArg Prod.snd (ha.symm.trans hb))))
        · exact Or.inr (Prod.ext (π.injective (congrArg Prod.snd (ha.symm.trans hb)))
            (π.injective (congrArg Prod.fst (ha.symm.trans hb))))
        · exact Or.inl (Prod.ext (π.injective (congrArg Prod.snd (ha.symm.trans hb)))
            (π.injective (congrArg Prod.fst (ha.symm.trans hb))))
      subst b
      cases Subtype.ext (p := fun e => e ∈ B a) he'
      rfl
    · intro e
      let v := π.symm (ends e.val).1
      let w := π.symm (ends e.val).2
      have hne : v ≠ w := fun h => hLoop e.val e.property (π.symm.injective h)
      obtain ⟨a,ha⟩ := completeFourPair_covers v w hne
      have hv : π v = (ends e.val).1 := π.apply_symm_apply _
      have hw : π w = (ends e.val).2 := π.apply_symm_apply _
      have hMem : e.val ∈ B a := by
        apply (mem_parallelBundle ends F _ _ _).mpr
        refine ⟨e.property,?_⟩
        rw [show ends e.val = (π v, π w) from Prod.ext hv.symm hw.symm]
        rcases ha with h | h
        · exact Or.inl (Prod.ext (congrArg π (congrArg Prod.fst h)) (congrArg π (congrArg Prod.snd h)))
        · exact Or.inr (Prod.ext (congrArg π (congrArg Prod.fst h)) (congrArg π (congrArg Prod.snd h)))
      exact ⟨⟨a,⟨e.val,hMem⟩⟩,Subtype.ext rfl⟩
  let φ := (Equiv.sigmaFiberEquiv completeFourIndex).symm.trans
    ((Equiv.sigmaCongrRight β).trans (Equiv.ofBijective collapse hBij))
  have hP : ∀ e, K4DegreeFour.ends e = completeFourPair (completeFourIndex e) := by decide
  refine ⟨φ,fun e => ?_⟩
  rw [hP]
  exact ((mem_parallelBundle ends F _ _ _).mp
    (β (completeFourIndex e) ⟨e,rfl⟩).property).2

/-- Every loopless, even four-vertex quotient with complete support
and maximum degree at most four has a compatible circuit partition
under the admissibility inequalities. -/
theorem exists_compatible_decomposition_of_k4_degree_four
    {E L : Type*} (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (F : Finset E) (hAdm : CutAdmissible ends label F)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hSupport : ∀ v w : Fin 4, v ≠ w → (parallelBundle ends F v w).Nonempty)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hFour : ∀ v, (quotientIncidences ends F v).card ≤ 4) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  obtain ⟨h01,h02,h03,hProfile⟩ := complete_four_degree_four_bundle_profile ends F hLoop hSupport hEven hFour
  have hRelabel : ∃ π : Equiv.Perm (Fin 4), ∀ a, let P := completeFourPair a
      (parallelBundle ends F (π P.1) (π P.2)).card = completeFourWeight a := by
    rcases hProfile with h | h | h
    · refine ⟨Equiv.refl _,fun a => ?_⟩
      fin_cases a <;> norm_num [completeFourPair,completeFourWeight,h.1,h.2.1,h.2.2,← h01,← h02,← h03]
    · refine ⟨Equiv.swap 1 2,fun a => ?_⟩
      fin_cases a <;>
        norm_num [completeFourPair,completeFourWeight,Equiv.swap_apply_def,h.1,h.2.1,h.2.2,
          ← h01,← h02,← h03,parallelBundle_comm ends F 2 1]
    · refine ⟨Equiv.swap 1 3,fun a => ?_⟩
      fin_cases a <;>
        norm_num [completeFourPair,completeFourWeight,Equiv.swap_apply_def,h.1,h.2.1,h.2.2,
          ← h01,← h02,← h03,parallelBundle_comm ends F 2 1,parallelBundle_comm ends F 3 1,
          parallelBundle_comm ends F 3 2]
  obtain ⟨π,hπ⟩ := hRelabel
  obtain ⟨φ,hφ⟩ := exists_k4_degree_four_coordinates ends F hLoop π hπ
  exact exists_compatible_decomposition_of_k4_degree_four_coordinates ends label F hAdm hFour π φ hφ

/-- A positive diagonal is impossible in the residual diamond when
both tips have degree at least four and both hubs have degree at most
four. Thus the prior diamond reduction closes this degree range. -/
theorem exists_compatible_decomposition_of_diamond_degree_four
    {E L : Type*} [Fintype L] (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (F : Finset E) (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hFour : ∀ v, (quotientIncidences ends F v).card ≤ 4) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  apply exists_compatible_decomposition_of_diamond_strict_tip_reduction ends label F hS hAdm hEven
  intro A hAF hAS _ _ hPos _ _ _ hDeg
  have hA (v : Fin 4) : (quotientIncidences ends A v).card ≤ 4 :=
    (card_le_card (filter_subset_filter _ hAF)).trans (hFour v)
  have hShore₀ : diamondShore false false = ({0} : Finset (Fin 4)) := by
    ext v
    fin_cases v <;> simp [diamondShore]
  have hShore₁ : diamondShore true true = ({2} : Finset (Fin 4))ᶜ := by
    ext v
    fin_cases v <;> simp [diamondShore]
  have hEta₀ := diamond_crossingCopies_card ends A hAS false false
  have hEta₁ := diamond_crossingCopies_card ends A hAS true true
  rw [hShore₀,crossingCopies_singleton_eq_incident ends A _ (diamond_no_loops ends A hAS)] at hEta₀
  rw [hShore₁,crossingCopies_compl,crossingCopies_singleton_eq_incident ends A _ (diamond_no_loops ends A hAS)] at hEta₁
  have hTip (u : Bool) := (diamond_tipCut_counts ends label A hAS u (0 : Fin 4)
    (label 0 (Classical.choose (card_pos.mp hPos)))).1
  have hT₀ := hTip false
  have hT₁ := hTip true
  rw [crossingCopies_singleton_eq_incident ends A _ (diamond_no_loops ends A hAS)] at hT₀ hT₁
  have hL := hDeg false
  have hR := hDeg true
  have hH₀ := hA 0
  have hH₁ := hA 2
  omega

end OverfullWork.ChenShan
