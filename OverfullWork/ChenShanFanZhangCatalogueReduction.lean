module

public import OverfullWork.ChenShanFanZhangShapeCoordinates
public import OverfullWork.ChenShanDegreeTwoSuppression

@[expose] public section

namespace OverfullWork.ChenShan.ThreeClassCertificate

open Finset ShannonColouring
open scoped Classical

variable {Q E L : Type*} [Fintype Q]

/-- A marked four-vertex quotient has a normalized endpoint layout even
when its vertices and original edge copies have arbitrary types. -/
theorem exists_normalized_original_layout
    (ends : E → Q × Q) (label : Q → E → L) (F M : Finset E)
    (π : Fin 4 ≃ Q)
    (shape : ThreeClassCircuitShape ends label F M (π 0))
    (hMarked : M ⊆ quotientIncidences ends F (π 0))
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hSize : 8 ≤ F.card ∧ F.card ≤ 11)
    (hRoot : (quotientIncidences ends F (π 0)).card = 6)
    (hDeg : ∀ v, (quotientIncidences ends F v).card ≤ 6)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hOther : ∃ w ≠ π 0, (quotientIncidences ends F w).card = 6) :
    ∃ P ∈ layoutsForScan, ∃ φ : Fin P.length ≃ ↥F,
      ∀ e, let pair := P.get e
        ends (φ e).val = (π pair.1,π pair.2) ∨ ends (φ e).val = (π pair.2,π pair.1) := by
  let σ : Fin F.card ≃ ↥F := Fintype.equivOfCardEq (by simp)
  let p (i : Fin F.card) := renamedEnds ends π.symm (σ i).val
  let P₀ : Endpoints := List.ofFn p
  have hLen : P₀.length = F.card := List.length_ofFn
  let φ₀ := (finCongr hLen).trans σ
  have hEnds₀ (e : Fin P₀.length) : ends (φ₀ e).val =
      (π (P₀.get e).1, π (P₀.get e).2) := by
    have hGet : P₀.get e = p ((finCongr hLen) e) := List.get_ofFn p e
    rw [hGet]
    simp [φ₀, p, renamedEnds]
  have hE (e : Fin P₀.length) := Or.inl (b := ends (φ₀ e).val =
    (π (P₀.get e).2, π (P₀.get e).1)) (hEnds₀ e)
  have hU : indexedCopies φ₀ F = univ := by
    ext e
    simp [mem_indexedCopies, (φ₀ e).property]
  have hI (v : Fin 4) : quotientIncidences P₀.get univ v =
      indexedCopies φ₀ (quotientIncidences ends F (π v)) := by
    rw [← hU]
    exact indexed_incidence ends F P₀ π φ₀ hE F v
  have hCard (v : Fin 4) : (quotientIncidences P₀.get univ v).card =
      (quotientIncidences ends F (π v)).card := by
    have hSub : quotientIncidences ends F (π v) ⊆ F := filter_subset _ _
    rw [hI, card_indexedCopies φ₀ hSub]
  have hm₀ : indexedCopies φ₀ M ⊆ quotientIncidences P₀.get univ 0 := by
    rw [hI]
    intro e he
    exact (mem_indexedCopies _ _ _).mpr (hMarked ((mem_indexedCopies _ _ _).mp he))
  have hLoop₀ (e : Fin P₀.length) (_ : e ∈ (univ : Finset (Fin P₀.length))) :
      (P₀.get e).1 ≠ (P₀.get e).2 := by
    intro he
    apply hLoop _ (φ₀ e).property
    rw [hEnds₀ e]
    exact congrArg π he
  obtain ⟨w,hw,hdw⟩ := hOther
  obtain ⟨a,rfl⟩ := π.surjective w
  obtain ⟨shape₀⟩ := indexed_shape ends F P₀ π φ₀ hE label M 0 shape
  obtain ⟨P,hP,ψ,hψ⟩ := exists_normalized_layout shape₀ hm₀ hLoop₀
    (by simpa [hLen] using hSize) ((hCard 0).trans hRoot)
    (fun v => hCard v ▸ hDeg (π v)) (fun v => hCard v ▸ hEven (π v))
    ⟨a,fun ha => hw (congrArg π ha),(hCard a).trans hdw⟩
  let valEquiv : ↥(univ : Finset (Fin P₀.length)) ≃ Fin P₀.length :=
    ⟨Subtype.val,fun i => ⟨i,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨P,hP,ψ.trans (valEquiv.trans φ₀),?_⟩
  intro e
  change ends (φ₀ (ψ e).val).val = _ ∨ ends (φ₀ (ψ e).val).val = _
  rw [hEnds₀]
  rcases hψ e with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h]; rfl)

/-- Relabel the vertices and normalize, retaining coordinates on each copy. -/
def renameLayout (σ : Equiv.Perm (Fin 4)) (P : Endpoints) : Endpoints :=
  normalizeEndpoints (P.map (Prod.map σ σ))

theorem renameLayout_coordinates (σ : Equiv.Perm (Fin 4)) (P : Endpoints) :
    ∃ τ : Fin (renameLayout σ P).length ≃ Fin P.length,
      ∀ i, let pair := (renameLayout σ P).get i
        P.get (τ i) = (σ.symm pair.1, σ.symm pair.2) ∨
          P.get (τ i) = (σ.symm pair.2, σ.symm pair.1) := by
  obtain ⟨τ,hτ⟩ := normalizeEndpoints_coordinates (P.map (Prod.map σ σ))
  let ψ : Fin (P.map (Prod.map σ σ)).length ≃ Fin P.length := finCongr (by simp)
  refine ⟨τ.trans ψ,?_⟩
  intro i
  change P.get (ψ (τ i)) = (σ.symm ((renameLayout σ P).get i).1, σ.symm ((renameLayout σ P).get i).2) ∨
    P.get (ψ (τ i)) = (σ.symm ((renameLayout σ P).get i).2, σ.symm ((renameLayout σ P).get i).1)
  have hGet : (P.map (Prod.map σ σ)).get (τ i) = Prod.map σ σ (P.get (ψ (τ i))) := by
    change (P.map (Prod.map σ σ))[(τ i).val] = _
    simp [ψ]
  rcases hτ i with h | h
  · rw [hGet] at h
    exact Or.inl (by simpa [Prod.map_apply',renameLayout] using congrArg (Prod.map σ.symm σ.symm) h.symm)
  · rw [hGet] at h
    exact Or.inr (by
      simpa [Prod.swap,Prod.map_apply',renameLayout] using congrArg (Prod.map σ.symm σ.symm) (congrArg Prod.swap h).symm)

private theorem profileOfMasks_eq_ofLayout (P : Endpoints) (A : Fin 4 → Finset (Fin P.length)) :
    profileOfMasks P (fun v => indexMask (A v)) = ofLayout P A := by
  apply List.ext_getElem
  · simp [profileOfMasks,ofLayout]
  · intro i hi hj
    simp [profileOfMasks,ofLayout,List.getElem_zipIdx]
    have hiP : i < P.length := by simpa [ofLayout] using hj
    constructor <;> apply Bool.eq_iff_iff.mpr <;>
      rw [decide_eq_true_eq] <;> exact testBit_indexMask_fin _ ⟨i,hiP⟩

private theorem decomposition_of_mem_catalogueKeys (p : Profile)
    (hp : sortedCopies p ∈ catalogueKeys) :
    HasCompatibleCircuitDecomposition (ThreeClassCertificate.ends p) (ThreeClassCertificate.label p) univ :=
  decomposition_of_catalogueMatches p (List.any_eq_true.mpr ⟨_,hp,by simp⟩)

/-- A nondecomposable four-vertex quotient has at least four incident
copies at every vertex. A vertex of support degree at most one gives a
separator. A degree-two vertex with distinct neighbors can be suppressed. -/
theorem four_le_copy_degree_of_obstruction
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hFour : Fintype.card Q = 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hAdm : CutAdmissible ends label F)
    (hBad : ¬ HasCompatibleCircuitDecomposition ends label F)
    (v : Q) : 4 ≤ (quotientIncidences ends F v).card := by
  obtain ⟨K,hK,coded,hFwd,hBack⟩ := exists_finite_incidence_labels ends label F
  letI : Fintype K := hK
  let G := quotientCopySupport ends F
  have hDeg : 2 ≤ G.degree v := by
    by_contra! hn
    exact hBad (hBack.decomposition (exists_compatible_decomposition_of_support_degree_le_one
      ends coded F hFour hLoop hEven (hFwd.cutAdmissible hAdm) v (by change G.degree v ≤ 1; omega)))
  have hNeighbors : 1 < (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hNeighbors
  have hAdjA : G.Adj a v := ((SimpleGraph.mem_neighborFinset G v a).mp ha).symm
  have hAdjB : G.Adj b v := ((SimpleGraph.mem_neighborFinset G v b).mp hb).symm
  obtain ⟨hav,x,hx,hEndsX⟩ := (support_adj_iff_copy ends F a v).mp hAdjA
  obtain ⟨hbv,y,hy,hEndsY⟩ := (support_adj_iff_copy ends F b v).mp hAdjB
  have hxI : x ∈ quotientIncidences ends F v := mem_filter.mpr
    ⟨hx,hEndsX.elim (fun h => Or.inr (congrArg Prod.snd h)) (fun h => Or.inl (congrArg Prod.fst h))⟩
  have hyI : y ∈ quotientIncidences ends F v := mem_filter.mpr
    ⟨hy,hEndsY.elim (fun h => Or.inr (congrArg Prod.snd h)) (fun h => Or.inl (congrArg Prod.fst h))⟩
  have hxy : x ≠ y := by
    intro h
    subst y
    rcases hEndsX with hx | hx <;> rcases hEndsY with hy | hy
    · exact hab (congrArg Prod.fst (hx.symm.trans hy))
    · exact hav (congrArg Prod.fst (hx.symm.trans hy))
    · exact hbv (congrArg Prod.fst (hy.symm.trans hx))
    · exact hab (congrArg Prod.snd (hx.symm.trans hy))
  by_contra hn
  have hSmall := Nat.lt_of_not_ge hn
  have hPair : ({x,y} : Finset E) ⊆ quotientIncidences ends F v := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact hxI
    · exact (mem_singleton.mp he).symm ▸ hyI
  have hTwo : (quotientIncidences ends F v).card = 2 := by
    have hAtLeast := card_le_card hPair
    rw [card_pair hxy] at hAtLeast
    obtain ⟨k,hk⟩ := hEven v
    omega
  have hAll : ({x,y} : Finset E) = quotientIncidences ends F v :=
    eq_of_subset_of_card_le hPair (by rw [card_pair hxy,hTwo])
  have hPath : QuotientTwoEdgePath ends F a v b x y :=
    ⟨hav,hbv,hab,(mem_parallelBundle _ _ _ _ _).mpr ⟨hx,hEndsX⟩,
      (mem_parallelBundle _ _ _ _ _).mpr ⟨hy,hEndsY⟩,fun e he hv => by
        have h : e ∈ quotientIncidences ends F v := mem_filter.mpr ⟨he,hv⟩
        simpa only [← hAll,mem_insert,mem_singleton] using h⟩
  exact hBad (hBack.decomposition (exists_compatible_decomposition_of_degree_two_path
    ends coded F a v b x y hPath hFour.le hLoop hEven (hFwd.cutAdmissible hAdm)))

/-- It suffices to check one layout per class of permutations that fix the
initial marked vertex. The original copy coordinates absorb the relabeling. -/
private theorem compatible_decomposition_of_order_le_four_of_layout_coordinates
    (representatives : List Endpoints)
    (hRep : ∀ P ∈ layoutsForScan, ∃ R ∈ representatives,
      ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ ∃ τ : Fin R.length ≃ Fin P.length,
      ∀ i, let pair := R.get i
        P.get (τ i) = (σ.symm pair.1, σ.symm pair.2) ∨
          P.get (τ i) = (σ.symm pair.2, σ.symm pair.1))
    (hCatalogue : ∀ P ∈ representatives, (∀ v, 4 ≤ layoutDegree P v) →
      ∀ p ∈ candidatesOn P, p ∈ catalogueKeys)
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hOrder : Fintype.card Q ≤ 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hAdm : CutAdmissible ends label F) :
    HasCompatibleCircuitDecomposition ends label F := by
  by_contra hBad
  obtain ⟨A,hAF,c,_,hMin,hLower,hUpper,hDegree,v,w,l,r,hvw,hl,hr⟩ :=
    exists_minimal_two_marked_vertices_obstruction ends F label hOrder hLoop hEven hAdm hBad
  have hALoop : ∀ e ∈ A, (ends e).1 ≠ (ends e).2 := fun e he => hLoop e (hAF he)
  have hFour : Fintype.card Q = 4 := by
    by_contra hn
    have hThree : Fintype.card Q ≤ 3 := by omega
    exact hMin.2.2.1 (compatible_decomposition_of_order_le_three
      ends c A hThree hALoop hMin.1 hMin.2.1)
  obtain ⟨M,hM,hLabel,hCuts,hCenters,_,hShape⟩ :=
    hMin.three_class_incidence_marks hALoop hOrder v l hl
  obtain ⟨z,hz,z',hz',hzz'⟩ := one_lt_card.mp hCenters
  have hzM := (mem_filter.mp hz).2
  have hz'M := (mem_filter.mp hz').2
  have hM' (u : Q) (hu : (M u).Nonempty) :
      (M u).card = 3 ∧ (quotientIncidences ends A u).card = 6 := by
    have hp := card_pos.mpr hu
    have hm := (hM u).2.resolve_left (by omega)
    have hcut := hCuts {u} u
    rw [crossingCopies_singleton_eq_incident ends A u hALoop,
      inter_eq_right.mpr (hM u).1,hm] at hcut
    exact ⟨hm,le_antisymm (hDegree u) hcut⟩
  let e : Fin 4 ≃ Q := Fintype.equivOfCardEq (by simp [hFour])
  let π := e.trans (Equiv.swap (e 0) z)
  have hz0 : π 0 = z := by simp [π]
  have hz0M : (M (π 0)).Nonempty := hz0 ▸ hzM
  obtain ⟨shape⟩ := hShape (π 0) hz0M
  obtain ⟨P,hP,φ,hEnds⟩ := exists_normalized_original_layout ends c A (M (π 0)) π
    shape (hM _).1 hALoop ⟨hLower,hUpper⟩ (hM' _ hz0M).2 hDegree hMin.1
    ⟨z',by simpa only [hz0] using hzz'.symm,(hM' _ hz'M).2⟩
  obtain ⟨R,hRepP,σ,hσ,τ,hτ⟩ := hRep P hP
  let θ := σ.symm.trans π
  have hθ0 : θ 0 = π 0 := by
    change π (σ.symm 0) = π 0
    rw [← hσ, σ.symm_apply_apply, hσ]
  let χ : Fin R.length ≃ ↥A := τ.trans φ
  have hNew (e : Fin R.length) : let pair := R.get e
      ends (χ e).val = (θ pair.1, θ pair.2) ∨ ends (χ e).val = (θ pair.2, θ pair.1) := by
    have hOld := hEnds (τ e)
    dsimp only at hOld
    rcases hτ e with h | h
    · rw [h] at hOld
      exact hOld
    · rw [h, or_comm] at hOld
      exact hOld
  have hEq (u : Q) (a b : E) (ha : a ∈ M u) (hb : b ∈ M u) : c u a = c u b :=
    (hLabel u a b ((hM u).1 ha) ((hM u).1 hb)).mpr (Or.inr ⟨ha,hb⟩)
  have hRmem := candidatesOn_of_original_copies ends A R θ χ hNew c M hALoop
    (fun u => ⟨(hM u).1,hM' u⟩) (hθ0 ▸ hz0M)
    hCenters (fun X u => by simpa only [inter_comm] using hCuts X u) hEq hShape
  rw [profileOfMasks_eq_ofLayout] at hRmem
  have hRDegree (u : Fin 4) : 4 ≤ layoutDegree R u := by
    have hU : indexedCopies χ A = univ := by
      ext e
      simp [mem_indexedCopies, (χ e).property]
    have hSub : quotientIncidences ends A (θ u) ⊆ A := filter_subset _ _
    rw [layoutDegree_eq_card, ← hU, indexed_incidence ends A R θ χ hNew,
      card_indexedCopies χ hSub]
    exact four_le_copy_degree_of_obstruction ends c A hFour hALoop hMin.1 hMin.2.1 hMin.2.2.1 _
  have hKey := hCatalogue R hRepP hRDegree _ hRmem
  exact hMin.2.2.1 (decomposition_of_layout ends c A M R (fun u => indexedCopies χ (M (θ u)))
    θ χ hNew (fun u a => mem_indexedCopies χ (M (θ u)) a)
    (fun u a b ha hb => (hLabel u a b ha hb).mp) (decomposition_of_mem_catalogueKeys _ hKey))

/-- Check only representative layouts under permutations fixing vertex zero. -/
theorem compatible_decomposition_of_order_le_four_of_rooted_layouts_minDegree
    (representatives : List Endpoints)
    (hRep : ∀ P ∈ layoutsForScan,
      ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ renameLayout σ P ∈ representatives)
    (hCatalogue : ∀ P ∈ representatives, (∀ v, 4 ≤ layoutDegree P v) →
      ∀ p ∈ candidatesOn P, p ∈ catalogueKeys)
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hOrder : Fintype.card Q ≤ 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hAdm : CutAdmissible ends label F) :
    HasCompatibleCircuitDecomposition ends label F := by
  apply compatible_decomposition_of_order_le_four_of_layout_coordinates representatives
    _ hCatalogue ends label F hOrder hLoop hEven hAdm
  intro P hP
  obtain ⟨σ,hσ,hm⟩ := hRep P hP
  exact ⟨renameLayout σ P,hm,σ,hσ,renameLayout_coordinates σ P⟩

theorem compatible_decomposition_of_order_le_four_of_rooted_layouts
    (representatives : List Endpoints)
    (hRep : ∀ P ∈ layoutsForScan,
      ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ renameLayout σ P ∈ representatives)
    (hCatalogue : ∀ P ∈ representatives, ∀ p ∈ candidatesOn P, p ∈ catalogueKeys)
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hOrder : Fintype.card Q ≤ 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hAdm : CutAdmissible ends label F) :
    HasCompatibleCircuitDecomposition ends label F :=
  compatible_decomposition_of_order_le_four_of_rooted_layouts_minDegree representatives hRep
    (fun P hP _ => hCatalogue P hP) ends label F hOrder hLoop hEven hAdm

/-- The full scan is the special case using the original coordinates. -/
theorem compatible_decomposition_of_order_le_four_of_catalogue
    (hCatalogue : ∀ p ∈ scanCandidates, p ∈ catalogueKeys)
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hOrder : Fintype.card Q ≤ 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hAdm : CutAdmissible ends label F) :
    HasCompatibleCircuitDecomposition ends label F :=
  compatible_decomposition_of_order_le_four_of_layout_coordinates layoutsForScan
    (fun P hP => ⟨P,hP,Equiv.refl _,rfl,Equiv.refl _,fun _ => Or.inl Prod.mk.eta.symm⟩)
    (fun P hP _ p hp => hCatalogue p (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨P,hP,hp⟩)))
    ends label F hOrder hLoop hEven hAdm

end OverfullWork.ChenShan.ThreeClassCertificate
