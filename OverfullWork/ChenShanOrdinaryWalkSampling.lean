module

public import OverfullWork.ChenShanRetainedNormalization
public import OverfullWork.OsthusStadenSuperregularAfterBridgeTrim
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

/-- The reserved place of each added vertex is a visit with both incident
coarse steps required. Consequently both cells of any other step
contain only original vertices. The incident-step maps describe a
closed walk, without choosing a starting point. -/
theorem ordinary_cells_of_unrequired_walk_step {V W E K : Type*}
    (A : W → Finset V) (U : Finset V) (parent : W → K)
    (src dst : E → W) (prev next : W → E)

    (hIncoming : ∀ e, prev (dst e) = e) (hOutgoing : ∀ e, next (src e) = e)
    (required : K → K → Prop)
    (hAdded : ∀ w, (A w ∩ U).Nonempty →
      required (parent (src (prev w))) (parent w) ∧
      required (parent w) (parent (dst (next w))))
    {e : E} (he : ¬required (parent (src e)) (parent (dst e))) :
    Disjoint (A (src e)) U ∧ Disjoint (A (dst e)) U := by
  refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · intro x hx hu
    have h := (hAdded (src e) ⟨x,mem_inter.mpr ⟨hx,hu⟩⟩).2
    rw [hOutgoing e] at h
    exact he h
  · intro x hx hu
    have h := (hAdded (dst e) ⟨x,mem_inter.mpr ⟨hx,hu⟩⟩).1
    rw [hIncoming e] at h
    exact he h

/-- The placement rule for the cyclic enumeration of the refined walk. -/
theorem ordinary_cells_of_unrequired_cyclic_step {V K : Type*} {l : ℕ}
    (A : Fin l → Finset V) (U : Finset V) (parent : Fin l → K)
    (required : K → K → Prop)
    (hAdded : ∀ w, (A w ∩ U).Nonempty →
      required (parent ((finRotate l).symm w)) (parent w) ∧
      required (parent w) (parent (finRotate l w)))
    {w : Fin l} (h : ¬required (parent w) (parent (finRotate l w))) :
    Disjoint (A w) U ∧ Disjoint (A (finRotate l w)) U :=
  ordinary_cells_of_unrequired_walk_step A U parent id (finRotate l) (finRotate l).symm id
    (finRotate l).symm_apply_apply (fun _ => rfl) required hAdded h

/-- The exact-quota graph supplies required coarse pairs; the full
Bernoulli sample supplies the other pairs. The same branch is used
for the two orientations of an unordered edge. -/
def mergeCoarsePairGraphs {V K : Type*} (owner : V → K) (required : K → K → Prop)
    (hSym : ∀ a b, required a b ↔ required b a) (R S : SimpleGraph V) : SimpleGraph V where
  Adj x y := if required (owner x) (owner y) then R.Adj x y else S.Adj x y
  symm := ⟨by
    intro x y h
    rw [← hSym (owner x) (owner y)]
    split_ifs at h ⊢
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨by intro x; split_ifs <;> simp⟩

theorem mergeCoarsePairGraphs_le {V K : Type*} (owner : V → K) (required : K → K → Prop)
    (hSym : ∀ a b, required a b ↔ required b a) {R S G : SimpleGraph V}
    (hR : R ≤ G) (hS : S ≤ G) :
    mergeCoarsePairGraphs owner required hSym R S ≤ G := by
  intro x y h
  change (if required (owner x) (owner y) then R.Adj x y else S.Adj x y) at h
  split_ifs at h
  · exact hR h
  · exact hS h

/-- Agreement on one coarse pair also gives agreement on each of its
refined subpairs. -/
theorem mergeCoarsePairGraphs_adj_on {V K : Type*} (owner : V → K) (required : K → K → Prop)
    (hSym : ∀ a b, required a b ↔ required b a) (R S : SimpleGraph V)
    {a b : K} {x y : V} (hx : owner x = a) (hy : owner y = b) :
    (mergeCoarsePairGraphs owner required hSym R S).Adj x y ↔
      (if required a b then R else S).Adj x y := by
  change (if required (owner x) (owner y) then R.Adj x y else S.Adj x y) ↔ _
  rw [hx,hy]
  split_ifs <;> rfl

/-- A cleaned ordinary walk pair stays superregular after thinning.
The original-degree estimates can be used for the full subpair
because both cells contain only original vertices. -/
theorem ordinary_walk_pair_superregular {V : Type*} [Fintype V]
    (G S : SimpleGraph V) (A B U : Finset V) (hAU : Disjoint A U) (hBU : Disjoint B U)
    {ε₀ ε β δ ρ d : ℝ}
    (hε : 0 < ε) (hεOne : ε ≤ 1) (hεOrder : ε₀ ≤ ε)
    (hρ : 0 < ρ) (hd : 0 ≤ d) (hdρ : d ≤ ρ)
    (hBudget : 2*(δ+ε₀+β) < ε) (hDegree : ε₀+δ ≤ ε)
    (hHostReg : IsUniform (retainedDigraph G) ε₀ A B)
    (hHostDensity : |density (retainedDigraph G) A B-ρ| ≤ β)
    (hRect : ∀ X ⊆ A, ∀ Y ⊆ B, ε*(A.card:ℝ) ≤ X.card → ε*(B.card:ℝ) ≤ Y.card →
      |density (retainedDigraph S) X Y-(d/ρ)*density (retainedDigraph G) X Y| ≤ δ)
    (hCleanA : ∀ x ∈ A, x ∉ U →
      |((B.filter (G.Adj x)).card : ℝ)-ρ*B.card| ≤ ε₀*B.card)
    (hCleanB : ∀ y ∈ B, y ∉ U →
      |((A.filter (G.Adj y)).card : ℝ)-ρ*A.card| ≤ ε₀*A.card)
    (hSampleA : ∀ x ∈ A,
      |((B.filter (S.Adj x)).card : ℝ)-(d/ρ)*((B.filter (G.Adj x)).card : ℝ)| ≤ δ*B.card)
    (hSampleB : ∀ y ∈ B,
      |((A.filter (S.Adj y)).card : ℝ)-(d/ρ)*((A.filter (G.Adj y)).card : ℝ)| ≤ δ*A.card) :
    IsSuperregularPair (retainedDigraph S) ε d A B := by
  have hRow (u v m : ℝ) (hm : 0 ≤ m) (hClean : |u-ρ*m| ≤ ε₀*m)
      (hSample : |v-(d/ρ)*u| ≤ δ*m) : |v-d*m| ≤ ε*m := by
    let p := d/ρ
    have hp : 0 ≤ p := div_nonneg hd hρ.le
    have hp₁ : p ≤ 1 := (div_le_one hρ).mpr hdρ
    have hScale : p*ρ = d := div_mul_cancel₀ _ hρ.ne'
    calc
      _ = |(v-p*u)+p*(u-ρ*m)| := by rw [mul_sub,← mul_assoc p,hScale]; congr 1; ring
      _ ≤ |v-p*u|+|p*(u-ρ*m)| := abs_add_le _ _
      _ ≤ δ*m+ε₀*m := by
        rw [abs_mul,abs_of_nonneg hp]
        exact add_le_add hSample ((mul_le_of_le_one_left (abs_nonneg _) hp₁).trans hClean)
      _ ≤ ε*m := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hDegree]) hm
  exact normalized_product_pair_superregular G S A B hε hεOne hεOrder hρ hd hdρ hBudget
    hHostReg hHostDensity hRect
    (fun x hx => hRow _ _ _ (Nat.cast_nonneg _) (hCleanA x hx (disjoint_left.mp hAU hx)) (hSampleA x hx))
    (fun y hy => hRow _ _ _ (Nat.cast_nonneg _) (hCleanB y hy (disjoint_left.mp hBU hy)) (hSampleB y hy))

/-- The selected graph's superregularity transfers on both types of
walk step after the two normalization operations are combined. -/
theorem mergeCoarsePairGraphs_superregular {V K : Type*} [Fintype V]
    (owner : V → K) (required : K → K → Prop)
    (hSym : ∀ a b, required a b ↔ required b a) (R S : SimpleGraph V)
    (A B : Finset V) (a b : K) (hA : ∀ x ∈ A, owner x = a) (hB : ∀ y ∈ B, owner y = b)
    {ε d : ℝ}
    (hReq : required a b → IsSuperregularPair (retainedDigraph R) ε d A B)
    (hOrd : ¬required a b → IsSuperregularPair (retainedDigraph S) ε d A B) :
    IsSuperregularPair (retainedDigraph (mergeCoarsePairGraphs owner required hSym R S)) ε d A B := by
  have h (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) :=
    mergeCoarsePairGraphs_adj_on owner required hSym R S (hA x hx) (hB y hy)
  by_cases hr : required a b
  · apply (hReq hr).congr_on
    intro x hx y hy
    exact (by simpa only [ite_eq_left hr] using (h x hx y hy).symm :
      R.Adj x y ↔ (mergeCoarsePairGraphs owner required hSym R S).Adj x y)
  · apply (hOrd hr).congr_on
    intro x hx y hy
    exact (by simpa only [ite_eq_right hr] using (h x hx y hy).symm :
      S.Adj x y ↔ (mergeCoarsePairGraphs owner required hSym R S).Adj x y)


/-- Append the full thinning of nonrequired pairs to a retained graph
that already handles the required pairs. The estimates refer to
the merged graph itself. -/
theorem exists_completed_coarse_pair_sampling {I K : Type*} [Fintype I]
    (τ ε δ : ℝ) (hτ : 0 < τ) (hε : 0 < ε) (hδ : 0 < δ)
    (cellsMax : ℕ := Fintype.card I) (hCellsMax : Fintype.card I ≤ cellsMax := by exact le_rfl) :
    ∀ {V : Type*} [Fintype V], coarseSamplingOrder cellsMax τ ε δ ≤ Fintype.card V →
      ∀ (G R : SimpleGraph V) (A : I → Finset V)
        (owner : V → K) (parent : I → K) (required : K → K → Prop) (rate : K → K → ℝ),
      R ≤ G → (∀ a b, required a b ↔ required b a) →
      (∀ i x, x ∈ A i → owner x = parent i) →
      (∀ i, τ*Fintype.card V ≤ ((A i).card : ℝ)) →
      (∀ a b, rate a b = rate b a) → (∀ a b, 0 ≤ rate a b) → (∀ a b, rate a b ≤ 1) →
      ∃ M : SimpleGraph V, M ≤ G ∧
        (∀ x y, required (owner x) (owner y) → (M.Adj x y ↔ R.Adj x y)) ∧
        (∀ x i, x ∉ A i → ¬required (owner x) (parent i) →
          |(((A i).filter (M.Adj x)).card : ℝ) -
            rate (owner x) (parent i)*((A i).filter (G.Adj x)).card| ≤ δ*(A i).card) ∧
        (∀ i j, Disjoint (A i) (A j) → ¬required (parent i) (parent j) →
          ∀ X ⊆ A i, ∀ Y ⊆ A j, ε*((A i).card:ℝ) ≤ X.card → ε*((A j).card:ℝ) ≤ Y.card →
          |density (retainedDigraph M) X Y -
            rate (parent i) (parent j)*density (retainedDigraph G) X Y| ≤ δ) := by
  intro V _ hn G R A owner parent required rate hRG hSym hParent hCells hSymRate hRate₀ hRate₁
  have hN := exists_coarse_rate_sample (I := I) (K := K) τ ε δ hτ hε hδ cellsMax hCellsMax (V := V)
  obtain ⟨S,hSG,hDegree,hCut⟩ := hN hn G A owner parent rate hParent hCells
    hSymRate hRate₀ hRate₁
  let M := mergeCoarsePairGraphs owner required hSym R S
  have hOrd (x y : V) (h : ¬required (owner x) (owner y)) : M.Adj x y ↔ S.Adj x y := by
    simpa only [ite_eq_right h] using mergeCoarsePairGraphs_adj_on owner required hSym R S
      (a := owner x) (b := owner y) rfl rfl
  refine ⟨M,mergeCoarsePairGraphs_le owner required hSym hRG hSG,?_,?_,?_⟩
  · intro x y h
    simpa only [ite_eq_left h] using mergeCoarsePairGraphs_adj_on owner required hSym R S
      (a := owner x) (b := owner y) rfl rfl
  · intro x i hx hr
    have hEq : (A i).filter (M.Adj x) = (A i).filter (S.Adj x) := by
      ext y
      simp only [mem_filter]
      exact and_congr_right fun hy => hOrd x y (by rwa [hParent i y hy])
    rw [hEq]
    exact hDegree x i hx
  · intro i j hij hr X hX Y hY hx hy
    have hEq := density_congr_on (retainedDigraph M) (retainedDigraph S) X Y
      (fun x hx y hy => hOrd x y (by rwa [hParent i x (hX hx),hParent j y (hY hy)]))
    rw [hEq]
    exact hCut i j hij X hX Y hY hx hy

/-- The ordinary pairs preserve relative neighborhood uniformity in
each source coarse class. The restriction specifies the source class,
and can include vertices added during the cluster adjustments. -/
theorem ordinary_refinement_uniform_after_sampling {V K : Type*} [Fintype V]
    (G M : SimpleGraph V) (owner : V → K) (a : K) (P A : Finset V)
    {ℓ : ℕ} {p δ ε₀ ε : ℝ}
    (hℓ : 0 < ℓ) (hSize : P.card = ℓ*A.card)
    (hp : 0 < p) (hε₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε)
    (hThreshold : p*ε₀+δ ≤ ε) (hError : (2+ε₀)*δ ≤ (ε-ε₀)*ε)
    (hBase : UniformProfileCell
      (fun x : {x // owner x = a} => outProfile (retainedDigraph G) x.val) P A ℓ ε₀)
    (hParent : ∀ x, owner x = a →
      |((P.filter (M.Adj x)).card : ℝ)-p*((P.filter (G.Adj x)).card : ℝ)| ≤ δ*P.card)
    (hCell : ∀ x, owner x = a →
      |((A.filter (M.Adj x)).card : ℝ)-p*((A.filter (G.Adj x)).card : ℝ)| ≤ δ*A.card) :
    UniformProfileCell (fun x : {x // owner x = a} => outProfile (retainedDigraph M) x.val) P A ℓ ε ∧
    UniformProfileCell (fun x : {x // owner x = a} => inProfile (retainedDigraph M) x.val) P A ℓ ε := by
  have hProfile (H : SimpleGraph V) (Q : Finset V) (x : V) :
      profileCount Q (outProfile (retainedDigraph H) x) = (Q.filter (H.Adj x)).card := by
    unfold profileCount outProfile
    congr 2
    ext y
    change y ∈ Q ∩ univ.filter (H.Adj x) ↔ y ∈ Q.filter (H.Adj x)
    simp
  have hOut : UniformProfileCell
      (fun x : {x // owner x = a} => outProfile (retainedDigraph M) x.val) P A ℓ ε := by
    apply uniformProfileCell_of_scaled_discrepancies
      (fun x : {x // owner x = a} => outProfile (retainedDigraph G) x.val)
      (fun x : {x // owner x = a} => outProfile (retainedDigraph M) x.val)
      P A hℓ hSize hp hε₀ hε hThreshold hError hBase
    · intro x
      rw [hProfile,hProfile]
      exact hParent x.val x.property
    · intro x
      rw [hProfile,hProfile]
      exact hCell x.val x.property
  refine ⟨hOut,?_⟩
  have hEq : (fun x : {x // owner x = a} => inProfile (retainedDigraph M) x.val) =
      (fun x : {x // owner x = a} => outProfile (retainedDigraph M) x.val) := by
    funext x
    ext y
    change y ∈ univ.filter (fun z => M.Adj z x.val) ↔ y ∈ univ.filter (M.Adj x.val)
    simp only [mem_filter,mem_univ,true_and]
    exact M.adj_comm y x.val
  rw [hEq]
  exact hOut

end OverfullWork.ChenShan
