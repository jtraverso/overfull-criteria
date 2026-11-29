module

public import OverfullWork.ChenShanReducedBlowupExpansion
public import OverfullWork.ChenShanSpanningCycleOrder
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

variable {I : Type*} [Fintype I]

private theorem visit_card : Fintype.card ExpandedCycleVisit = 3 := by decide

/-- Each base vertex has three visits in each interval. -/
theorem base_projection_fibres (f : ℕ) (a : I) :
    fibreWeight (fun x : Copy (Fin f) I => x.2.1) univ a = 3*f := by
  unfold fibreWeight
  rw [card_filter,Fintype.sum_prod_type]
  have hInner : (∑ x : I × ExpandedCycleVisit, if x.1 = a then (1 : ℕ) else 0) = 3 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = (∑ i : I, if i = a then (3 : ℕ) else 0) := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i = a <;> simp [hi,visit_card]
      _ = _ := by simp
  simp only [hInner,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_comm]

/-- The inherited bipartition, Hamilton successor, expansion and
semidegrees on the actual expanded reduced graph. -/
theorem expanded_reduced_inputs {h f : ℕ} (hh : 0 < h) (hf : 0 < f)
    (base : Fin h ≃ I) (s : Equiv.Perm I) (R : Digraph I) (p : I → Bool)
    (hBip : ∀ x y, R.Adj x y → p y = !p x)
    (hSym : ∀ x y, R.Adj x y → R.Adj y x)
    (hBase : ∀ i, base (finRotate h i) = s (base i)) (hs : ∀ x, R.Adj x (s x))
    (n r t q r' t' : ℕ)
    (hSize : ∀ b, Fintype.card (Side p b) = n)
    (hq : 0 < q) (hWidth : 2*t ≤ n)
    (hCut : (3*f)*t+n*(q-1) ≤ t')
    (hGrowth : n*(q-1)+r' ≤ (3*f)*r) (hNbr : r' ≤ q*r)
    (hExp : BipartiteExpandsAt R p r t) :
    let proj (x : Copy (Fin f) I) := x.2.1
    let D := fibrePullback R proj proj
    let p' := p ∘ proj
    let e := cycleOrder (f := f) base s
    let g := e.permCongr (finRotate (f*(h*3)))
    let root := e ⟨0,by positivity⟩
    (∀ b, Fintype.card (Side p' b) = n*(3*f)) ∧
      BipartiteExpandsAt D p' r' t' ∧
      (∀ x y, D.Adj x y → p' y = !p' x) ∧
      (∀ x, D.Adj x (g x)) ∧
      (∀ x, p' (g x) = !p' x) ∧
      (∀ x, g.SameCycle root x) ∧
      ∀ x, inDegree D x = inDegree R (proj x)*(3*f) ∧
        outDegree D x = outDegree R (proj x)*(3*f) := by
  intro proj D p' e g root
  have hfib : ∀ a, fibreWeight proj univ a = 3*f := base_projection_fibres f
  have hbip' (x y : Copy (Fin f) I) (hxy : D.Adj x y) : p' y = !p' x :=
    hBip (proj x) (proj y) hxy
  have hAdj (x : Copy (Fin f) I) : D.Adj x (g x) := by
    obtain ⟨i,rfl⟩ := e.surjective x
    have hg : g (e i) = e (finRotate _ i) := by
      simp only [g,Equiv.permCongr_apply,Equiv.symm_apply_apply]
    rw [hg]
    exact required_over_base_cycle s (finRotate f) (base ⟨0,hh⟩) R.Adj hSym hs
      (Or.inl (cycleOrder_succ hh hf base s hBase i))
  refine ⟨fun b => ?_, ?_, hbip', hAdj, fun x => hbip' _ _ (hAdj x), ?_, ?_⟩
  · rw [fibrePullback_side_card p proj (3*f) hfib,hSize]
  · exact fibrePullback_bipartiteExpandsAt R p proj (3*f) n r t q r' t' hfib hSize
      (by omega) hq hWidth hCut hGrowth hNbr hExp
  · exact spanning_conjugate_finRotate e root
  · exact fibrePullback_semidegrees R proj proj (3*f) hfib hfib

private theorem walk_scale_of_blowup_radius (n m r R L : ℕ) (hn : 0 < n)
    (hRadius : m*r*r ≤ 2*n*R) (hScale : 144*n^4 ≤ (2*L)*r^4) :
    36*(n*m)*(n*m) ≤ (2*L)*R*R := by
  have hA := Nat.mul_le_mul_right (m*m) hScale
  have hB := Nat.mul_le_mul_left (2*L) (Nat.mul_le_mul hRadius hRadius)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*n*n by positivity)
  calc
    (36*(n*m)*(n*m))*(4*n*n) = (144*n^4)*(m*m) := by ring
    _ ≤ ((2*L)*r^4)*(m*m) := hA
    _ = (2*L)*((m*r*r)*(m*r*r)) := by ring
    _ ≤ (2*L)*((2*n*R)*(2*n*R)) := hB
    _ = ((2*L)*R*R)*(4*n*n) := by ring

/-- Construct the initial bi-universal walk on the actual expanded
reduced graph of §5.1.3. The walk parameter is `2*L`. -/
theorem exists_expanded_bi_universal_walk {h f : ℕ} (hh : 0 < h) (hf : 0 < f)
    (base : Fin h ≃ I) (s : Equiv.Perm I) (R : Digraph I) (p : I → Bool)
    (hBip : ∀ x y, R.Adj x y → p y = !p x)
    (hSym : ∀ x y, R.Adj x y → R.Adj y x)
    (hBase : ∀ i, base (finRotate h i) = s (base i)) (hs : ∀ x, R.Adj x (s x))
    (n r t L : ℕ) (hSize : ∀ b, Fintype.card (Side p b) = n)
    (hr : 0 < r) (hrt : r ≤ t) (hWidth : 2*t ≤ n) (hSmall : 6*r ≤ n)
    (hScale : 144*n^4 ≤ (2*L)*r^4) (hExp : BipartiteExpandsAt R p r t)
    (hOut : ∀ x, 2*t+r ≤ outDegree R x) (hIn : ∀ x, 2*t ≤ inDegree R x) :
    let proj (x : Copy (Fin f) I) := x.2.1
    let D := fibrePullback R proj proj
    let p' := p ∘ proj
    let e := cycleOrder (f := f) base s
    let g := e.permCongr (finRotate (f*(h*3)))
    let root := e ⟨0,by positivity⟩
    ∃ tail : Copy (Fin f) I → List (Copy (Fin f) I),
      (∀ j, DirectedListRoutes.Route (reindexSources D g.symm) j (g (g j)) (tail j) ∧
        (j :: tail j).Nodup ∧ 4*(tail j).length*(tail j).length ≤ 2*L) ∧
      ∃ (pad : Bool → Copy (Fin f) I → ℕ),
        let E := (Bool × Copy (Fin f) I) ⊕ (ChordPositions tail ⊕ Padding pad)
        ∃ (a b : E → Copy (Fin f) I) (part : E → Bool) (ρ : Equiv.Perm E),
          (∀ j, ρ.SameCycle (Sum.inl (false,root)) j) ∧
          (∀ j, a (ρ j) = b j ∧ D.Adj (a j) (b j)) ∧
          (∀ j : ChordPositions tail, a (Sum.inr (Sum.inl j)) = chordSource g tail j ∧
            b (Sum.inr (Sum.inl j)) = chordTarget tail j ∧ part (Sum.inr (Sum.inl j)) = p' j.1) ∧
          (∀ j, (¬ ∃ c : ChordPositions tail, Sum.inr (Sum.inl c) = j) → b j = g (a j)) ∧
          ∀ bit x, partDegree a part bit x = L ∧ partDegree b part bit x = L := by
  intro proj D p' e g root
  let m := 3*f
  let q := m*r/(2*n)+1
  let r' := min (q*r) (m*r-n*(q-1))
  let t' := 2*m*t
  obtain ⟨hq,hr',hCut,hGrowth,hNbr,hRadius⟩ :=
    blowup_expansion_parameters n m r t (by dsimp [m]; omega) hr hrt hWidth
  have hInputs := expanded_reduced_inputs hh hf base s R p hBip hSym hBase hs
    n r t q r' t' hSize hq hWidth hCut hGrowth hNbr hExp
  change (∀ b, Fintype.card (Side p' b) = n*m) ∧
    BipartiteExpandsAt D p' r' t' ∧
    (∀ x y, D.Adj x y → p' y = !p' x) ∧ (∀ x, D.Adj x (g x)) ∧
    (∀ x, p' (g x) = !p' x) ∧ (∀ x, g.SameCycle root x) ∧
    (∀ x, inDegree D x = inDegree R (proj x)*m ∧ outDegree D x = outDegree R (proj x)*m) at hInputs
  obtain ⟨hSize',hExp',hBip',hs',hp',hCycle',hDegree⟩ := hInputs
  have hRle : r' ≤ m*r := by omega
  have hn : 0 < n := by omega
  have hSmall' : 6*r' ≤ n*m := by
    have h₁ := Nat.mul_le_mul_left 6 hRle
    have h₂ := Nat.mul_le_mul_right m hSmall
    nlinarith only [h₁,h₂]
  refine exists_bi_universal_walk_of_bipartite_expansion D g root p' (n*m) r' t' L
    hp' hBip' hs' hCycle' hSize' hr' hSmall' (walk_scale_of_blowup_radius n m r r' L hn hRadius hScale)
    hExp' ?_ ?_
  · intro x
    rw [(hDegree x).2]
    have h₁ := Nat.mul_le_mul_right m (hOut (proj x))
    have hDiv : r'/3 ≤ m*r := (Nat.div_le_self _ _).trans hRle
    dsimp [t']
    nlinarith only [h₁,hDiv]
  · intro x
    rw [(hDegree x).1]
    have h₁ := Nat.mul_le_mul_right m (hIn (proj x))
    exact (show t' = (2*t)*m by dsimp [t']; ring).trans_le h₁

end OverfullWork.ChenShan.ExpandedCycleVisit
