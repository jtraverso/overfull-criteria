module

public import OverfullWork.ChenShanBoundaryExteriorLayer

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS
open scoped Classical

universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]

/-- A common choice of parameters for every even residual piece. -/
def BoundaryPieceFactorizer (s N : ℕ) (α ε ν τ : ℝ) : Prop :=
  ∀ {U : Type u} {W : Type v} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (emb : U ↪ W) (H : SimpleGraph U) [DecidableRel H.Adj]
    (M : MultiGraph W) (k a d : ℕ) (hub : Option W),
    N ≤ Fintype.card U → Even (Fintype.card U) → Even (Fintype.card W) →
    α * (Fintype.card U : ℝ) ≤ k → (a : ℝ) ≤ ε * (Fintype.card U : ℝ) →
    Fintype.card W - Fintype.card U ≤ s + 2 →
    M.IsRegularOfDegree k →
    (∀ x y, H.Adj x y → M.supportGraph.Adj (emb x) (emb y)) →
    (∀ w, k - a ≤ H.degree w) → ExpandsInside H ν τ univ →
    a ≤ d → 3 * d ≤ k →
    (∀ x ∉ (univ : Finset U).map emb, some x ≠ hub →
      M.degreeInto ((univ : Finset U).map emb)ᶜ x ≤ d) →
    ∃ C : M.EdgeColoring k, C.IsFactorization

theorem exists_boundary_piece_factorizer (s : ℕ) (α : ℝ) (hα : 0 < α) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ ν τ : ℝ, 0 < ν → ν ≤ τ → τ ≤ τ₀ →
      ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ BoundaryPieceFactorizer.{u,v} s N α ε ν τ :=
  boundary_factor_even_piece.{u,v} α (s + 2) hα

/-- Apply the even-piece theorem on the parity-adjusted ordinary
support. The entire retained shore embeds with its original
multiplicities and degrees. In a contraction the only vertex
outside this embedded shore is the contracted vertex. -/
theorem boundary_factor_piece_from_shore [DecidableEq W] (M : MultiGraph V) (J : MultiGraph W)
    (S T : Finset V) (hST : S ⊆ T) (emb : ↥T ↪ W) (hub : Option W)
    (hRange : ∀ x : W, some x ≠ hub → x ∈ Set.range emb)
    (hMult : ∀ x y : ↥T, J.mult s(emb x,emb y) = M.mult s(x.val,y.val))
    (hDegree : ∀ v : ↥T, J.degree (emb v) = M.degree v.val)
    (H : SimpleGraph ↥S) [DecidableRel H.Adj]
    (hH : H ≤ M.supportGraph.induce (S : Set V))
    (k a d s N : ℕ) (α ε ν τ : ℝ)
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hνOne : ν ≤ 1)
    (hτ : 0 ≤ τ) (hτHalf : τ ≤ 1 / 2)
    (hExp : ExpandsInside H ν τ univ)
    (hWindow : 4 ≤ τ * (S.card : ℝ)) (hSurplus : 8 ≤ ν * (S.card : ℝ))
    (hMin : ∀ v : ↥S, k - a ≤ (M.supportGraph.induce (S : Set V)).degree v)
    (hSize : N + 1 ≤ S.card) (hDensity : α * (S.card : ℝ) ≤ k)
    (hError : ((a + 1 : ℕ) : ℝ) ≤ ε * ((S.card - 1 : ℕ) : ℝ))
    (hExceptional : Fintype.card W ≤ S.card + s + 1)
    (hReg : J.IsRegularOfDegree k) (hEven : Even (Fintype.card W))
    (hSmall : a + 1 ≤ d) (hSlack : 3 * d ≤ k)
    (hOutside : ∀ S' : Finset V, (S' = S ∨ ∃ x ∈ S, S' = S.erase x) →
      ∀ v ∈ T, v ∉ S' → M.degreeInto S'ᶜ v ≤ d)
    (hFactor : BoundaryPieceFactorizer.{u,v} s N α ε (ν / 2) (2 * τ)) :
    ∃ C : J.EdgeColoring k, C.IsFactorization := by
  obtain ⟨S',hEven',hSub,hLoss,hTrim,hExpand⟩ := boundary_even_trim_of_retained_reserve
    M S H hH ν τ hν hνOne hτ hτHalf hExp hWindow hSurplus
  let Q := M.supportGraph.induce (S' : Set V)
  let inc : ↥S' ↪ ↥T := ⟨fun v => ⟨v.val,hST (hSub v.property)⟩,
    fun x y h => Subtype.ext (congrArg (fun w : ↥T => w.val) h)⟩
  let f := inc.trans emb
  have hCard := card_le_card hSub
  have hU : Fintype.card ↥S' = S'.card := Fintype.card_coe S'
  have hAd (x y : ↥S') (hxy : Q.Adj x y) : J.supportGraph.Adj (f x) (f y) := by
    change 0 < J.mult s(emb (inc x),emb (inc y))
    rw [hMult]
    exact hxy
  refine hFactor f Q J k (a + 1) d hub (by rw [hU]; omega) (by rwa [hU]) hEven
    ?_ ?_ (by rw [hU]; omega) hReg hAd
    (boundary_trimmed_support_min_degree M.supportGraph S S' k a hTrim hMin) ?_
    hSmall hSlack ?_
  · rw [hU]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hCard) hα).trans hDensity
  · rw [hU]
    have hb : S.card - 1 ≤ S'.card := by omega
    exact hError.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hε)
  · convert hExpand using 1
  · intro x hx hh
    obtain ⟨v,rfl⟩ := hRange x hh
    have hv : v.val ∉ S' := by
      intro hvS
      apply hx
      exact mem_map.mpr ⟨⟨v.val,hvS⟩,mem_univ _,congrArg emb (Subtype.ext rfl)⟩
    let R := (univ : Finset ↥S').map inc
    have hR : R.map (Function.Embedding.subtype _) = S' := by
      ext w
      simp only [R,Finset.map_map,mem_map,mem_univ,true_and]
      exact ⟨fun ⟨u,hu⟩ => hu ▸ u.property,fun hw => ⟨⟨w,hw⟩,rfl⟩⟩
    have heq := boundary_degreeInto_compl_transport M J T emb hDegree hMult R v
    rw [hR,show R.map emb = (univ : Finset ↥S').map f from Finset.map_map _ _ _] at heq
    exact heq.trans_le (hOutside S' hTrim v.val v.property hv)

open MultiGraph.GeneralCopies ShannonColouring

set_option maxHeartbeats 600000 in

/-- In both parity branches, the actual piece of Step 4 meets the
local factorization hypotheses once the common numerical budgets
and the retained reserve are given. -/
theorem distinguished_boundary_factor_core_pieces (G : MultiGraph V) (F L : Finset (Copies G))
    (A B : Finset V) (hAB : Disjoint A B) (M : SimpleGraph V)
    (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (h k a r₀ d s N : ℕ) (α ε ν τ : ℝ)
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hνOne : ν ≤ 1)
    (hτ : 0 ≤ τ) (hτHalf : τ ≤ 1 / 2)
    (hRegG : G.IsRegularOfDegree h) (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (hZ : ((A ∪ B)ᶜ : Finset V).card ≤ s)
    (hSmall : a + 1 ≤ d) (hExceptional : h - r₀ + a ≤ d) (hSlack : 3 * d ≤ k)
    (hFactor : BoundaryPieceFactorizer.{u,u} s N α ε (ν / 2) (2 * τ)) :
    let p := boundaryPatternOfMatching M A B (A ∪ B)ᶜ
    let P := distinguishedBoundaryQuotient A B p
    F ∩ P.real G = L → L.card = (if P.oddCase then k else 0) →
    (∀ e ∈ L, ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨
      ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B)) →
    (∀ j, boundaryResourceUsed j p = true → r₀ ≤ (boundaryResourceCopies G A B j).card) →
    ∀ b : Bool, let S := if b then B else A
      let T := P.shore {if b then P.join.2 else P.join.1}
      (∀ v ∈ S, crossingIncidence G S v ≤ a) →
      N + 1 ≤ S.card → α * (S.card : ℝ) ≤ k →
      ((a + 1 : ℕ) : ℝ) ≤ ε * ((S.card - 1 : ℕ) : ℝ) →
      4 ≤ τ * (S.card : ℝ) → 8 ≤ ν * (S.card : ℝ) →
      (∀ v : ↥S, k - a ≤ ((boundaryGraphOfCopies G F).supportGraph.induce (S : Set V)).degree v) →
      ∀ (R : SimpleGraph ↥S) [DecidableRel R.Adj],
        R ≤ (boundaryGraphOfCopies G F).supportGraph.induce (S : Set V) →
        ExpandsInside R ν τ univ →
        (P.oddCase = true →
          ∃ C : (boundaryContractedPiece G F T).EdgeColoring k, C.IsFactorization) ∧
        (P.oddCase = false →
          ∃ C : (boundaryIsolatedPiece G F T).EdgeColoring k, C.IsFactorization) := by
  intro p P hLeft hL hBetween hReserve b S T hCross hN hDensity hError hWindow hSurplus hMin R _ hR hExp
  have hS : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨hST,hDiff⟩ := distinguished_boundary_core_shore A B hAB p b hS
  have hOrder : (T \ S).card + S.card = T.card := card_sdiff_add_card_eq_card hST
  have hDiffCard : (T \ S).card ≤ s := (card_le_card hDiff).trans hZ
  have hOut (S' : Finset V) (hTrim : S' = S ∨ ∃ x ∈ S, S' = S.erase x)
      (v : V) (hvT : v ∈ T) (hv : v ∉ S') :
      (boundaryGraphOfCopies G F).degreeInto S'ᶜ v ≤ d :=
    (distinguished_boundary_trimmed_exterior_bound G F A B hAB M hPerfect h r₀ a hRegG b hS
      hReserve hCross S' hTrim v hvT hv).trans hExceptional
  have hPiece := distinguished_boundary_residual_core_pieces G F L A B hAB M hPerfect k hReg
    hLeft hL hBetween b
  constructor
  · intro hOdd
    obtain ⟨hReg',hEven⟩ := hPiece.1 hOdd
    let emb : ↥T ↪ Option ↥T := ⟨Option.some,Option.some_injective _⟩
    have hRange (x : Option ↥T) (hx : some x ≠ some none) : x ∈ Set.range emb := by
      cases x with
      | none => exact (hx rfl).elim
      | some v => exact ⟨v,rfl⟩
    apply boundary_factor_piece_from_shore _ _ S T hST emb (some none) hRange
      (boundary_contracted_mult_some G F T) (boundary_contracted_degree_some G F T)
      R hR k a d s N α ε ν τ hα hε hν hνOne hτ hτHalf hExp hWindow hSurplus hMin hN hDensity
      hError ?_ hReg' hEven hSmall hSlack hOut hFactor
    rw [Fintype.card_option,Fintype.card_coe]
    omega
  · intro hEven
    obtain ⟨hClosed,hReg',hEven'⟩ := hPiece.2 hEven
    apply boundary_factor_piece_from_shore _ _ S T hST (Function.Embedding.refl _) none
      (fun x _ => ⟨x,rfl⟩) (boundary_isolated_mult G F T) (boundary_isolated_degree G F T hClosed)
      R hR k a d s N α ε ν τ hα hε hν hνOne hτ hτHalf hExp hWindow hSurplus hMin hN hDensity
      hError ?_ hReg' (by rwa [Fintype.card_coe]) hSmall hSlack hOut hFactor
    rw [Fintype.card_coe]
    omega

end OverfullWork.ChenShan
