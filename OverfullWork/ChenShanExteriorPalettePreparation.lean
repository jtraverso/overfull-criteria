module

public import OverfullWork.ChenShanExteriorPaletteSampling
public import OverfullWork.ChenShanPaletteRecolouring
public import OverfullWork.ChenShanRecutRextInputs

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

/-- The core sides, low special vertices, and all other exterior
vertices use the same role assignment throughout palette selection. -/
def exteriorPaletteRole {V : Type*} [DecidableEq V]
    (A B low : Finset V) (prefer : V → Bool) (x : V) : PaletteVertexRole :=
  if x ∈ A then .coreA else if x ∈ B then .coreB else if x ∈ low then .low
  else if prefer x then .prefersB else .prefersA

theorem exteriorPaletteRole_core {V : Type*} [DecidableEq V]
    (A B low : Finset V) (prefer : V → Bool) (x : V) :
    (exteriorPaletteRole A B low prefer x).isCore = true ↔ x ∈ A ∪ B := by
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> by_cases hl : x ∈ low <;>
    cases ht : prefer x <;> simp [exteriorPaletteRole,PaletteVertexRole.isCore,ha,hb,hl,ht]

/-- The degree gap classifies every exceptional vertex, using density
for the ordinary vertices and the gap for the special set. -/
theorem exists_exterior_low_set {V : Type*} [Fintype V] [DecidableEq V]
    (outside special : Finset V) (degree : V → ℕ) (z k : ℕ) (β θ₀ : ℝ)
    (hZ : special.card ≤ z) (hk : 0 < k) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β)
    (hOrd : ∀ x ∈ outside, x ∉ special → β*k ≤ (degree x:ℝ)) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ θ₀ ∧ θ₀/(2^16*((z:ℝ)+1))^z ≤ θ ∧
    ∃ low : Finset V, low ⊆ outside ∧ low.card ≤ z ∧
      (∀ x ∈ low, (degree x:ℝ) < θ*k/(2^16*((z:ℝ)+1))) ∧
      ∀ x ∈ outside \ low, θ*k ≤ (degree x:ℝ) := by
  obtain ⟨θ,hPos,hUpper,hLower,hGap⟩ :=
    exists_empty_special_degree_interval special (fun x => (degree x:ℝ))
      z k θ₀ hZ (by exact_mod_cast hk) hθ
  let low := (special ∩ outside).filter (fun x => (degree x:ℝ) < θ*k/(2^16*((z:ℝ)+1)))
  refine ⟨θ,hPos,hUpper,hLower,low,(filter_subset _ _).trans inter_subset_right,
    (card_le_card ((filter_subset _ _).trans inter_subset_left)).trans hZ,?_,?_⟩
  · exact fun x hx => (mem_filter.mp hx).2
  · intro x hx
    obtain ⟨ho,hn⟩ := mem_sdiff.mp hx
    by_cases hs : x ∈ special
    · exact (hGap x hs).resolve_left (fun h => hn (mem_filter.mpr ⟨mem_inter.mpr ⟨hs,ho⟩,h⟩))
    · exact (mul_le_mul_of_nonneg_right (hUpper.trans hθβ) (Nat.cast_nonneg _)).trans (hOrd x ho hs)

/-- The per-color count of a correction family is bounded by the
coverage estimate of the equilibrated exterior coloring. -/
theorem exterior_family_weight_of_balanced_coloring
    {V : Type*} [Fintype V] [DecidableEq V] {M : MultiGraph V} {k : ℕ}
    (C : M.EdgeColoring k) (A B : Finset V) (hAB : Disjoint A B)
    (colour : Copies M → Fin k) (E : Finset (Copies M)) (j : Fin k)
    (hProper : ∀ v i d e, v ∈ d.1 → v ∈ e.1 → colour d = i → colour e = i → d = e)
    (hUsed : ∀ v i, (∃ d, v ∈ d.1 ∧ colour d = i) ↔ (C.colourGraph i).degree v = 1)
    (hCore : ∀ d ∈ E, ∃ v ∈ A ∪ B, v ∈ d.1) :
    (((E.filter (fun d => colour d = j)).card):ℝ) ≤ (sideCount C A j:ℝ)+(sideCount C B j:ℝ) := by
  have hBound := exterior_family_colour_count_le_core_coverage M colour (A ∪ B) E j hProper hCore
  have hCount : (((A ∪ B).filter (fun v => ∃ d : Copies M, v ∈ d.1 ∧ colour d = j)).card:ℤ) =
      sideCount C A j+sideCount C B j := by
    unfold sideCount
    rw [card_eq_sum_ones,Nat.cast_sum,sum_filter,
      ←sum_union (f := fun v => ((C.colourGraph j).degree v:ℤ)) hAB]
    apply sum_congr rfl
    intro v _
    simp only [hUsed]
    have hd := C.colourGraph_degree_le_one j v
    by_cases h : (C.colourGraph j).degree v = 1
    · simp [h]
    · have hz : (C.colourGraph j).degree v = 0 := by omega
      simp [hz]
  exact_mod_cast (show (((E.filter (fun d => colour d = j)).card):ℤ) ≤ _ from
    (by exact_mod_cast hBound : (((E.filter (fun d => colour d = j)).card):ℤ) ≤
      (((A ∪ B).filter (fun v => ∃ d : Copies M, v ∈ d.1 ∧ colour d = j)).card:ℤ)).trans_eq hCount)

/-- The two signs used for correction include only copies with a core end. -/
theorem exterior_correction_families_meet_core
    {V : Type*} [Fintype V] [DecidableEq V] (M : MultiGraph V)
    (role : V → PaletteVertexRole) (U : Finset V)
    (hRole : ∀ x, (role x).isCore = true ↔ x ∈ U) (b : Bool) :
    let E := if b then palettePlusCopies (ends M) role univ else paletteMinusCopies (ends M) role univ
    ∀ d ∈ E, ∃ x ∈ U, x ∈ d.1 := by
  intro E d hd
  let x := (ends M d).1
  let y := (ends M d).2
  have hSign : (if b then (role x).plus (role y) else (role x).minus (role y)) = true := by
    cases b <;> simpa [E,palettePlusCopies,paletteMinusCopies,x,y] using hd
  have h : (role x).isCore = true ∨ (role y).isCore = true := by
    cases b <;> cases hx : role x <;> cases hy : role y <;>
      simp [hx,hy,PaletteVertexRole.isCore,PaletteVertexRole.plus,PaletteVertexRole.minus] at hSign ⊢
  exact h.elim
    (fun hx => ⟨x,(hRole _).mp hx,(incident_iff M d x).1 (Or.inl rfl)⟩)
    (fun hy => ⟨y,(hRole _).mp hy,(incident_iff M d y).1 (Or.inr rfl)⟩)

/-- A linear bound on the shore order and a small exterior degree
give the per-color budget before the balanced coloring is chosen. -/
theorem exterior_palette_coverage_budget (m a mass k : ℕ) (C ζ : ℝ)
    (hk : 0 < k) (hMass : mass ≤ m*a) (hSize : (m:ℝ) ≤ C*k)
    (hSmall : 4*C*(a:ℝ) ≤ ζ*k) (hOrder : (8:ℝ) ≤ ζ*k) :
    2*(mass:ℝ)/k+4 ≤ ζ*k := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hM : (mass:ℝ) ≤ (m:ℝ)*a := by exact_mod_cast hMass
  have hSum : (mass:ℝ) ≤ (C*k)*(a:ℝ) :=
    hM.trans (mul_le_mul_of_nonneg_right hSize (Nat.cast_nonneg _))
  have hDivide := (div_le_div_of_nonneg_right hSum hkR.le)
  have hEq : (C*(k:ℝ)*a)/k = C*a := by field_simp
  rw [hEq] at hDivide
  rw [mul_div_assoc]
  nlinarith only [hDivide,hSmall,hOrder]

/-- The coloring, blocks of colors and incidence estimates chosen
before the physical recut is labelled. -/
def ExteriorPaletteCertificate {V : Type*} [Fintype V] [DecidableEq V]
    (q z k : ℕ) (β θmin θ₀ δ : ℝ) (M : MultiGraph V) (A B : Finset V)
    (θ : ℝ) (low : Finset V) (balanced : M.EdgeColoring k)
    (colour : Copies M → Fin k) (k₁ k₂ : ℕ) (P : Fin q ⊕ Fin 7 → Finset (Fin k)) : Prop :=
  let c (x : V) := M.degreeInto (A ∪ B) x
  θmin ≤ θ ∧ θ ≤ θ₀ ∧ low ⊆ (A ∪ B)ᶜ ∧ low.card ≤ z ∧
  (∀ x ∈ low, (c x:ℝ) < θ*k/(2^16*((z:ℝ)+1))) ∧
  (∀ x ∈ (A ∪ B)ᶜ \ low, θ*k ≤ (c x:ℝ)) ∧
  (∀ i, sideCount balanced A i = sideCount balanced B i) ∧
  (∀ d, balanced.col d.1 (colour d) = 1) ∧
  (∀ v j d e, v ∈ d.1 → v ∈ e.1 → colour d = j → colour e = j → d = e) ∧
  0 < k₁ ∧ 0 < k₂ ∧ Even k₁ ∧ Even k₂ ∧
  let s : Fin q ⊕ Fin 7 → ℕ := Sum.elim (fun _ => k₁) (fun _ => k₂)
  let role := exteriorPaletteRole A B low (rextPreferredSide M (fun b => if b then B else A))
  let row (x : V) := paletteCoreRow (ends M) role univ x
  let E (b : Bool) := if b then palettePlusCopies (ends M) role univ
    else paletteMinusCopies (ends M) role univ
  (∀ i, δ ≤ (s i:ℝ)/k ∧ (P i).card = s i) ∧
  (k₁:ℝ)/k ≤ β*(1/(q:ℝ))^2*θmin/2^18 ∧
  (k₂:ℝ)/k ≤ β*(1/7)^2*θmin/2^18 ∧
  (q:ℝ)*k₁+7*k₂ ≤ β*θmin*k/400 ∧
  (q:ℝ)*k₁ ≤ β*(1/7)*θmin*k/400 ∧
  (5/4)*(q:ℝ)*((k₁:ℝ)/k) ≤ (1/7)^2/1024 ∧
  Pairwise (fun i j => Disjoint (P i) (P j)) ∧
  (∀ Q : Finset (Fin k), paletteCopyCoreGap (ends M) role (univ.filter (fun d => colour d ∈ Q)) = 0) ∧
  (∀ i x, x ∈ (A ∪ B)ᶜ \ low →
    let r := ((row x).filter (fun d => colour d ∈ P i)).card
    (15/16:ℝ)*((s i:ℝ)/k)*c x ≤ r ∧ (r:ℝ) ≤ 2*((s i:ℝ)/k)*c x) ∧
  (∀ i x, x ∈ low → (row x).filter (fun d => colour d ∈ P i) = ∅) ∧
  (∀ i b, θ*k/2^16 ≤ ((E b).card:ℝ) →
    (((E b).filter (fun d => colour d ∈ P i)).card:ℝ) ≤
      (5/4:ℝ)*((s i:ℝ)/k)*(E b).card) ∧
  ∀ i b, ((E b).card:ℝ) < θ*k/2^16 → (E b).filter (fun d => colour d ∈ P i) = ∅

/-- Size requirements (5.2) for prescribed fine and coarse palettes. -/
def ExteriorPaletteSizes (q k k₁ k₂ : ℕ) (β θmin δ : ℝ) : Prop :=
  0 < k₁ ∧ 0 < k₂ ∧ Even k₁ ∧ Even k₂ ∧
  let p₁ : ℝ := 1/q
  let p₂ : ℝ := 1/7
  let fraction₁ := (k₁:ℝ)/k
  let fraction₂ := (k₂:ℝ)/k
  δ ≤ fraction₁ ∧ δ ≤ fraction₂ ∧
  fraction₁ ≤ β*p₁^2*θmin/2^18 ∧ fraction₂ ≤ β*p₂^2*θmin/2^18 ∧
  (q:ℝ)*k₁+7*k₂ ≤ β*θmin*k/400 ∧
  (q:ℝ)*k₁ ≤ β*p₂*θmin*k/400 ∧
  (5/4)*(q:ℝ)*fraction₁ ≤ p₂^2/1024

/-- Choose the exterior palettes with the two sizes already fixed.
This permits the round counts in (5.10) to determine the sizes. -/
theorem exists_two_exterior_palette_families_with_sizes
    (q z : ℕ) (C Ccore β θ₀ δ : ℝ) (hδ : 0 < δ)
    (hC : 0 ≤ C) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β) :
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {k k₁ k₂ : ℕ} {M : MultiGraph V}
      (A B special : Finset V) (a : ℕ),
      ExteriorPaletteSizes q k k₁ k₂ β θmin δ → Nonempty (M.EdgeColoring k) →
      N ≤ k → Disjoint A B → Even ((A ∪ B)ᶜ.card) →
      (∀ v ∈ (A ∪ B)ᶜ, M.degree v = k) →
      (∑ v ∈ A, M.degree v) = (∑ v ∈ B, M.degree v) →
      (∀ v ∈ A, M.degree v ≤ a) →
      (A.card:ℝ) ≤ Ccore*k → 4*Ccore*(a:ℝ) ≤ ζ*k →
      (((A ∪ B)ᶜ.card):ℝ) ≤ C*k → special.card ≤ z →
      let c (x : V) := M.degreeInto (A ∪ B) x
      (∀ x ∈ (A ∪ B)ᶜ, x ∉ special → β*k ≤ (c x:ℝ)) →
      ∃ (θ : ℝ) (low : Finset V) (balanced : M.EdgeColoring k)
        (colour : Copies M → Fin k) (P : Fin q ⊕ Fin 7 → Finset (Fin k)),
        ExteriorPaletteCertificate q z k β θmin θ₀ δ M A B θ low balanced colour k₁ k₂ P := by
  intro θmin
  have hMin : 0 < θmin := by dsimp [θmin]; positivity
  have hLower : θmin ≤ θ₀ := by
    apply div_le_self hθ.le
    exact one_le_pow₀ (by nlinarith only [Nat.cast_nonneg (α := ℝ) z])
  obtain ⟨ζ,hζ,Npalette,hPalette⟩ :=
    exists_exterior_copy_palettes (q+7) C θmin δ (θmin/2^16)
      hC hMin (hLower.trans (hθβ.trans hβOne)) hδ (by positivity)
  let Ncoverage := ⌈8/ζ⌉₊
  refine ⟨ζ,hζ,max (max 1 Ncoverage) Npalette,?_⟩
  intro V _ _ k k₁ k₂ M A B special a hSizes hInitial hN hAB hEven hSat hBalance hDegree hCoreSize hSmallDegree hCount hZ c hOrd
  obtain ⟨initial⟩ := hInitial
  have hBase := (le_max_left (max 1 Ncoverage) Npalette).trans hN
  have hk : 0 < k := (le_max_left _ _).trans hBase
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hN' := (le_max_right (max 1 Ncoverage) Npalette).trans hN
  let mass := A.card*a
  have hMass : (∑ v ∈ A, M.degree v) ≤ mass := by
    calc
      _ ≤ ∑ _v ∈ A, a := sum_le_sum hDegree
      _ = mass := by simp [mass]
  have hCoverageOrder : (8:ℝ) ≤ ζ*k := by
    have hBound : (8:ℝ)/ζ ≤ (k:ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right 1 Ncoverage).trans hBase)
    simpa only [mul_comm] using (div_le_iff₀ hζ).mp hBound
  have hWeight := exterior_palette_coverage_budget A.card a mass k Ccore ζ hk le_rfl
    hCoreSize hSmallDegree hCoverageOrder
  obtain ⟨θ,ht,hUpper,hTheta,low,hLowSub,hLowCard,hLow,hActive⟩ :=
    exists_exterior_low_set (A ∪ B)ᶜ special c z k β θ₀ hZ hk hθ hθβ hOrd
  obtain ⟨balanced,hSide,_,hCoverage⟩ :=
    exists_balanced_palette_coloring_with_core_bound initial A B mass hk hAB hEven hSat hBalance hMass
  obtain ⟨hk₁,hk₂,hEven₁,hEven₂,hLower₁,hLower₂,hUpper₁,hUpper₂,hSum,hFine,hCoarse⟩ := hSizes
  let s : Fin q ⊕ Fin 7 → ℕ := Sum.elim (fun _ => k₁) (fun _ => k₂)
  let role := exteriorPaletteRole A B low (rextPreferredSide M (fun b => if b then B else A))
  have hRoleA (x : V) : role x = .coreA ↔ x ∈ A := by
    unfold role exteriorPaletteRole
    by_cases ha : x ∈ A
    · simp [ha]
    · by_cases hb : x ∈ B
      · simp [ha,hb]
      · by_cases hl : x ∈ low
        · simp [ha,hb,hl]
        · rw [ite_eq_right ha,ite_eq_right hb,ite_eq_right hl]
          simp only [ha,iff_false]
          split <;> decide
  have hRoleB (x : V) : role x = .coreB ↔ x ∈ B := by
    unfold role exteriorPaletteRole
    by_cases ha : x ∈ A
    · have hb : x ∉ B := fun h => Finset.disjoint_left.mp hAB ha h
      simp [ha,hb]
    · by_cases hb : x ∈ B
      · simp [ha,hb]
      · by_cases hl : x ∈ low
        · simp [ha,hb,hl]
        · rw [ite_eq_right ha,ite_eq_right hb,ite_eq_right hl]
          simp only [hb,iff_false]
          split <;> decide
  obtain ⟨colour,hCol,hProper,hUsed,hGap⟩ :=
    exists_labelled_balanced_palette_copies balanced A B role hRoleA hRoleB hSide
  let E (b : Bool) := if b then palettePlusCopies (ends M) role univ else paletteMinusCopies (ends M) role univ
  let large (b : Bool) := θ*k/2^16 ≤ ((E b).card:ℝ)
  let small (b : Bool) := if large b then ∅ else E b
  let row (x : V) := paletteCoreRow (ends M) role univ x
  have hRow (x : V) : (row x).card = c x :=
    exterior_palette_core_row_card M role (A ∪ B) x (exteriorPaletteRole_core A B low _)
  let forbidden := low.biUnion (fun x => (row x).image colour) ∪
    (small false).image colour ∪ (small true).image colour
  let allowed := (univ : Finset (Fin k)) \ forbidden
  have hSmall (b : Bool) : ((small b).card:ℝ) ≤ θ*k/2^16 := by
    dsimp only [small]
    split
    · simp [show 0 ≤ θ*k/2^16 by positivity]
    · exact le_of_not_ge ‹¬large b›
  obtain ⟨_,hAllowed,_,hRemaining,hLowEmpty,hSmallEmpty⟩ :=
    exterior_palette_copy_exclusions M colour role low small z (θ*k) (by positivity)
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
        (hUpper.trans (hθβ.trans hβOne)) hkR.le))
      hProper hLowCard (fun x hx => by rw [hRow]; exact (hLow x hx).le) hSmall
  have hSlots : (∑ i, s i) ≤ allowed.card := by
    have hs : (∑ i, s i) = q*k₁+7*k₂ := by simp [s,Fintype.sum_sum_type]
    rw [hs]
    have hβθ : β*θmin ≤ 1 := by
      nlinarith only [mul_le_mul hβOne (hLower.trans (hθβ.trans hβOne)) hMin.le
        (by norm_num : (0:ℝ) ≤ 1)]
    have h := mul_le_mul_of_nonneg_right hβθ hkR.le
    exact_mod_cast (show (q:ℝ)*k₁+7*k₂ ≤ allowed.card by linarith only [h,hSum,hAllowed,hkR])
  have hFrac (i : Fin q ⊕ Fin 7) : δ ≤ (s i:ℝ)/k := by
    cases i
    · exact hLower₁
    · exact hLower₂
  let active := (A ∪ B)ᶜ \ low
  have hActiveCount : (active.card:ℝ) ≤ C*k := by
    have hLe : active.card ≤ ((A ∪ B)ᶜ : Finset V).card := card_le_card sdiff_subset
    exact (by exact_mod_cast hLe : (active.card:ℝ) ≤ ((A ∪ B)ᶜ : Finset V).card).trans hCount
  obtain ⟨P,hP,hDis,hInc,hFam⟩ :=
    hPalette k hN' M colour role active allowed E s large
      (by simp) hActiveCount
      hAllowed hSlots (fun i => (le_div_iff₀ hkR).mp (hFrac i)) hProper
      (fun x hx => by rw [hRow]; exact (mul_le_mul_of_nonneg_right hTheta hkR.le).trans (hActive x hx))
      (fun x hx => hRemaining x (by rw [hRow]; exact hActive x hx))
      (fun b hb => by
        rw [div_mul_eq_mul_div]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTheta hkR.le)
          (by positivity : (0:ℝ) ≤ 2^16)).trans hb)
      (fun b _ j _ => (exterior_family_weight_of_balanced_coloring balanced A B hAB colour (E b) j
        hProper hUsed (exterior_correction_families_meet_core M role (A ∪ B)
          (exteriorPaletteRole_core A B low _) b)).trans ((hCoverage j).trans hWeight))
  refine ⟨θ,low,balanced,colour,P,hTheta,hUpper,hLowSub,hLowCard,hLow,hActive,hSide,hCol,hProper,
    hk₁,hk₂,hEven₁,hEven₂,fun i => ⟨hFrac i,(hP i).1⟩,hUpper₁,hUpper₂,hSum,hFine,hCoarse,
    hDis,hGap,?_,?_,hFam,?_⟩
  · intro i x hx
    have h := hInc i x hx
    rwa [hRow x] at h
  · intro i x hx
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    have hd' : d ∈ (row x).filter (fun e => colour e ∈ allowed) :=
      mem_filter.mpr ⟨(mem_filter.mp hd).1,(hP i).2 (mem_filter.mp hd).2⟩
    rw [hLowEmpty x hx] at hd'
    exact notMem_empty d hd'
  · intro i b hb
    have h := hSmallEmpty b
    have hn : ¬large b := not_le_of_gt hb
    simp only [small,ite_eq_right hn] at h
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    have hd' : d ∈ (E b).filter (fun e => colour e ∈ allowed) :=
      mem_filter.mpr ⟨(mem_filter.mp hd).1,(hP i).2 (mem_filter.mp hd).2⟩
    rw [h] at hd'
    exact notMem_empty d hd'

/-- Choose palette sizes when only their inequalities matter. -/
theorem exists_two_exterior_palette_families
    (q z : ℕ) (hq : 0 < q) (C Ccore β θ₀ : ℝ)
    (hC : 0 ≤ C) (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β) :
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    ∃ δ ζ : ℝ, 0 < δ ∧ 0 < ζ ∧ ∃ N : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {M : MultiGraph V}
      (A B special : Finset V) (a : ℕ),
      Nonempty (M.EdgeColoring k) →
      N ≤ k → Disjoint A B → Even ((A ∪ B)ᶜ.card) →
      (∀ v ∈ (A ∪ B)ᶜ, M.degree v = k) →
      (∑ v ∈ A, M.degree v) = (∑ v ∈ B, M.degree v) →
      (∀ v ∈ A, M.degree v ≤ a) →
      (A.card:ℝ) ≤ Ccore*k → 4*Ccore*(a:ℝ) ≤ ζ*k →
      (((A ∪ B)ᶜ.card):ℝ) ≤ C*k → special.card ≤ z →
      let c (x : V) := M.degreeInto (A ∪ B) x
      (∀ x ∈ (A ∪ B)ᶜ, x ∉ special → β*k ≤ (c x:ℝ)) →
      ∃ (θ : ℝ) (low : Finset V) (balanced : M.EdgeColoring k)
        (colour : Copies M → Fin k) (k₁ k₂ : ℕ) (P : Fin q ⊕ Fin 7 → Finset (Fin k)),
        ExteriorPaletteCertificate q z k β θmin θ₀ δ M A B θ low balanced colour k₁ k₂ P := by
  intro θmin
  have hMin : 0 < θmin := by dsimp only [θmin]; positivity
  obtain ⟨δ,hδ,Nsize,hSizes⟩ := exists_even_palette_sizes q hq β θmin hβ hMin
  obtain ⟨ζ,hζ,Npalette,hPalette⟩ :=
    exists_two_exterior_palette_families_with_sizes q z C Ccore β θ₀ δ hδ
      hC hβOne hθ hθβ
  refine ⟨δ,ζ,hδ,hζ,max Nsize Npalette,?_⟩
  intro V _ _ k M A B special a hInitial hN hAB hEven hSat hBalance hDegree
    hCoreSize hSmallDegree hCount hZ c hOrd
  obtain ⟨k₁,k₂,hSizes'⟩ := hSizes k ((le_max_left _ _).trans hN)
  have hFixed : ExteriorPaletteSizes q k k₁ k₂ β θmin δ := hSizes'
  obtain ⟨θ,low,balanced,colour,P,hCert⟩ :=
    hPalette A B special a hFixed hInitial ((le_max_right _ _).trans hN)
      hAB hEven hSat hBalance hDegree hCoreSize hSmallDegree hCount hZ hOrd
  exact ⟨θ,low,balanced,colour,k₁,k₂,P,hCert⟩

end OverfullWork.ChenShan
