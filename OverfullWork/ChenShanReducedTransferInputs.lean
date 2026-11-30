module

public import OverfullWork.ChenShanRobustPurePartition
public import OverfullWork.BipartiteRobustMargin

@[expose] public section

/-! The transfer lemmas use an undirected graph and explicit shores.
A symmetric bipartite quotient provides exactly those data. -/

namespace OverfullWork.ChenShan.BiUniversalWalkPadding
open Finset DirectedRobustExpansion
open scoped Classical

variable {I : Type*} [Fintype I]

omit [Fintype I] in
/-- Regard the actual symmetric quotient as a simple graph. -/
def simpleReducedGraph (R : Digraph I) (p : I → Bool)
    (hCross : ∀ x y, R.Adj x y → p y = !p x)
    (hSym : ∀ x y, R.Adj x y → R.Adj y x) : SimpleGraph I where
  Adj := R.Adj
  symm := ⟨hSym⟩
  loopless := ⟨fun x h => by cases hx : p x <;> simpa [hx] using hCross x x h⟩

/-- On an actual bipartite quotient the directed robust neighborhood of
a shore set is the undirected robust neighborhood on the opposite shore. -/
theorem simpleReducedGraph_expandsTo (R : Digraph I) (p : I → Bool)
    (hCross : ∀ x y, R.Adj x y → p y = !p x)
    (hSym : ∀ x y, R.Adj x y → R.Adj y x) (r t : ℕ) (hr : 0 < r)
    (hRob : BipartiteExpandsAt R p r t) (b : Bool) :
    let G := simpleReducedGraph R p hCross hSym
    let A := (univ : Finset I).filter (fun x => p x = b)
    let B := (univ : Finset I).filter (fun x => p x = !b)
    BipartiteRobustMargin.ExpandsTo G A B r t := by
  intro G A B S hS hlo hhi
  let e : ↥A ≃ Side p b := Equiv.subtypeEquivRight (by intro x; simp [A])
  have hSize : A.card = Fintype.card (Side p b) :=
    (Fintype.card_coe A).symm.trans (Fintype.card_congr e)
  have hSb x (hx : x ∈ S) : p x = b := (mem_filter.mp (hS hx)).2
  have hEq (v : I) : PrunedCore.neighboursIn G S v = inNeighbours R S v := by
    rw [RobustExpansion.neighboursIn_eq_filter_card]
    unfold inNeighbours
    congr 1
    ext x
    simp only [mem_filter]
    exact and_congr_right (fun _ => ⟨hSym v x,hSym x v⟩)
  have hNbr : neighbourhood R r S = BipartiteRobustMargin.neighbours G B r S := by
    ext v
    simp only [neighbourhood,BipartiteRobustMargin.neighbours,B,mem_filter,mem_univ,true_and,hEq]
    refine ⟨fun hv => ⟨?_,hv⟩,And.right⟩
    have hPos : 0 < inNeighbours R S v := hr.trans_le hv
    obtain ⟨x,hx⟩ := card_pos.mp hPos
    obtain ⟨hxS,hxv⟩ := mem_filter.mp hx
    exact (hCross x v hxv).trans (congrArg Bool.not (hSb x hxS))
  rw [←hNbr]
  exact hRob b S hSb hlo (hSize ▸ hhi)

/-- In a bipartite quotient every neighbor is on the opposite shore.
The same degree bound can therefore be used in a shore-to-shore route. -/
theorem simpleReducedGraph_opposite_degree (R : Digraph I) (p : I → Bool)
    (hCross : ∀ x y, R.Adj x y → p y = !p x)
    (hSym : ∀ x y, R.Adj x y → R.Adj y x) (v : I) :
    let G := simpleReducedGraph R p hCross hSym
    let B := (univ : Finset I).filter (fun x => p x = !p v)
    PrunedCore.neighboursIn G B v = outDegree R v := by
  intro G B
  rw [RobustExpansion.neighboursIn_eq_filter_card]
  unfold outDegree
  congr 1
  ext x
  simp only [B,mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun h => ⟨hCross v x h,h⟩⟩

/-- The successor on the alternating Hamilton cycle maps a whole
indexed shore onto the opposite shore used by the transfer lemmas. -/
theorem cycle_opposite_shore (p : I → Bool) (s : Equiv.Perm I)
    (hSwap : ∀ x, p (s x) = !p x) (b : Bool) :
    ((univ : Finset (Side p b)).map
      ((Function.Embedding.subtype (fun x => p x = b)).trans s.toEmbedding)) =
    (univ : Finset I).filter (fun x => p x = !b) := by
  ext x
  simp only [mem_map,mem_univ,true_and,mem_filter,Function.Embedding.trans_apply,
    Function.Embedding.subtype_apply,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨v,rfl⟩
    rw [hSwap,v.prop]
  · intro hx
    have he := hSwap (s.symm x)
    rw [s.apply_symm_apply,hx] at he
    have hpre : p (s.symm x) = b := by
      simpa only [Bool.not_not] using (congrArg Bool.not he).symm
    exact ⟨⟨s.symm x,hpre⟩,s.apply_symm_apply x⟩

/-- A positive normalized reach gives a route length bound independent
of the number of clusters. -/
theorem transfer_path_length_of_normalized_radius (h r : ℕ) (ρ : ℝ)
    (hρ : 0 < ρ) (hReach : ρ*(h:ℝ) ≤ (r:ℝ)) :
    h/r+3 ≤ ⌈1/ρ⌉₊+3 := by
  apply Nat.add_le_add_right
  by_cases hz : h = 0
  · simp [hz]
  have hp : (0:ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hDiv : ((h/r:ℕ):ℝ)*(r:ℝ) ≤ (h:ℝ) := by exact_mod_cast Nat.div_mul_le_self h r
  have hMul := mul_le_mul_of_nonneg_left hReach (Nat.cast_nonneg (h/r))
  have hRaw : ((h/r:ℕ):ℝ)*ρ ≤ 1 :=
    (mul_le_mul_iff_right₀ hp).mp (by linarith only [hMul,hDiv])
  exact (Nat.cast_le (α := ℝ)).mp (((le_div_iff₀ hρ).mpr hRaw).trans (Nat.le_ceil _))

/-- Split the robust radius into a forbidden-set budget and residual
reach. Both the congestion bound and the route length can be fixed
from the normalized radius before the reduced order is known. -/
theorem reduced_transfer_routing_budgets (h r t : ℕ) (ρ : ℝ)
    (hρ : 0 < ρ) (hr : 2 ≤ r) (hRadius : ρ*(h:ℝ) ≤ (r:ℝ)) :
    let reach := r-1
    let reachAfter := r/2
    let forbidden := reachAfter-1
    let congestion := ⌈3/ρ⌉₊
    0 < reachAfter ∧ reach+1 = r ∧ forbidden+reachAfter ≤ reach ∧
      t+forbidden+1 ≤ 2*t+r ∧ h ≤ congestion*(forbidden+1) ∧
      h/reachAfter+3 ≤ congestion+3 := by
  intro reach reachAfter forbidden congestion
  have hp : 0 < reachAfter := by dsimp only [reachAfter]; omega
  have hf : forbidden+1 = reachAfter := by dsimp only [forbidden]; omega
  have hThird : r ≤ 3*reachAfter := by dsimp only [reachAfter]; omega
  have hThirdR : (r:ℝ) ≤ 3*(reachAfter:ℝ) := by exact_mod_cast hThird
  have hReach : (ρ/3)*(h:ℝ) ≤ (reachAfter:ℝ) := by linarith only [hRadius,hThirdR]
  refine ⟨hp,by dsimp only [reach]; omega,?_,?_,?_,?_⟩
  · dsimp only [forbidden,reachAfter,reach]
    omega
  · dsimp only [forbidden,reachAfter]
    omega
  · rw [hf]
    have hCeil := Nat.le_ceil (3/ρ)
    have hDen := (div_le_iff₀ hρ).mp hCeil
    have hPay := mul_le_mul_of_nonneg_right hDen (Nat.cast_nonneg reachAfter)
    have hResult : (h:ℝ) ≤ (congestion:ℝ)*(reachAfter:ℝ) := by
      apply (mul_le_mul_iff_right₀ hρ).mp
      dsimp only [congestion]
      linarith only [hPay,hReach]
    exact_mod_cast hResult
  · have hLength := transfer_path_length_of_normalized_radius h reachAfter (ρ/3)
      (by positivity) hReach
    simpa only [congestion,one_div_div,div_one] using hLength

/-- Instantiate the expansion, degree, reach and congestion inputs
of the routed batches on the symmetric reduced graph. -/
theorem reduced_graph_transfer_inputs (R : Digraph I) (p : I → Bool)
    (hCross : ∀ x y, R.Adj x y → p y = !p x)
    (hSym : ∀ x y, R.Adj x y → R.Adj y x) (s : Equiv.Perm I)
    (hs : ∀ x, R.Adj x (s x)) (h r t : ℕ) (ρ : ℝ)
    (hρ : 0 < ρ) (hr : 2 ≤ r) (hRadius : ρ*(h:ℝ) ≤ (r:ℝ))
    (hRob : BipartiteExpandsAt R p r t) (hDegree : ∀ x, 2*t+r ≤ outDegree R x) :
    let G := simpleReducedGraph R p hCross hSym
    let A (b : Bool) := (univ : Finset (Side p b)).map (Function.Embedding.subtype _)
    let B (b : Bool) := (univ : Finset (Side p b)).map
      ((Function.Embedding.subtype _).trans s.toEmbedding)
    let reach := r-1
    let reachAfter := r/2
    let forbidden := reachAfter-1
    let congestion := ⌈3/ρ⌉₊
    (∀ b, BipartiteRobustMargin.ExpandsTo G (A b) (B b) (reach+1) t) ∧
    (∀ b x, x ∈ A b → t+forbidden+1 ≤ PrunedCore.neighboursIn G (B b) x) ∧
    (∀ b x, x ∈ B b → t+1 ≤ PrunedCore.neighboursIn G (A b) x) ∧
    0 < reachAfter ∧ forbidden+reachAfter ≤ reach ∧ h ≤ congestion*(forbidden+1) ∧
    h/reachAfter+3 ≤ congestion+3 := by
  intro G A B reach reachAfter forbidden congestion
  obtain ⟨hPos,hReach,hForbid,hOut,hCong,hLength⟩ := reduced_transfer_routing_budgets h r t ρ hρ hr hRadius
  have hSwap x : p (s x) = !p x := hCross x (s x) (hs x)
  have hA b : A b = (univ : Finset I).filter (fun x => p x = b) := by
    ext x
    simp only [A,mem_map,mem_univ,true_and,mem_filter,Function.Embedding.subtype_apply]
    exact ⟨fun ⟨y,hy⟩ => hy ▸ y.prop,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have hB b : B b = (univ : Finset I).filter (fun x => p x = !b) :=
    cycle_opposite_shore p s hSwap b
  refine ⟨?_,?_,?_,hPos,hForbid,hCong,hLength⟩
  · intro b
    rw [hA,hB,hReach]
    exact simpleReducedGraph_expandsTo R p hCross hSym r t (by omega) hRob b
  · intro b x hx
    rw [hA] at hx
    rw [hB]
    have hp := (mem_filter.mp hx).2
    rw [←hp, simpleReducedGraph_opposite_degree R p hCross hSym]
    exact hOut.trans (hDegree x)
  · intro b x hx
    rw [hB] at hx
    rw [hA]
    have hp := (mem_filter.mp hx).2
    have hp' : b = !p x := by simp only [hp,Bool.not_not]
    rw [hp', simpleReducedGraph_opposite_degree R p hCross hSym]
    exact (show t+1 ≤ 2*t+r by omega).trans (hDegree x)

end OverfullWork.ChenShan.BiUniversalWalkPadding
