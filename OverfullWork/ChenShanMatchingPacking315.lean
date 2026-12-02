module

public import OverfullWork.ChenShanCrossingPackingSchedule
public import OverfullWork.ChenShanCrossingPackingSample
public import OverfullWork.ChenShanCrossingPackingMargins
public import OverfullWork.ChenShanCrossingPackingOrientation

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

universe u v

/-- The fixed-input packing used in Chen–Shan §5.1.6. Each crossing
matching covers exactly the vertices not omitted by its exterior
color. The final unused graph retains the required robust radius. -/
theorem exists_chen_shan_crossing_matching_packing (α γ p ν τ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) (hγOne : γ < 1) (hp : 0 < p) (hpγ : p < γ/8)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ < p*α/100) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ {L : Type u} {R : Type v} [Fintype L] [Fintype R]
        (m q : ℕ) (Δ : ℝ) (G : Finset (L × R)) (X : ℕ → Finset L) (Y : ℕ → Finset R),
        N ≤ m → Fintype.card L = m → Fintype.card R = m →
        α*m ≤ Δ → (q:ℝ) ≤ Δ-γ*m →
        CrossingExpandsReal G ν τ →
        (∀ x, |((crossingRow G x).card:ℝ)-Δ| ≤ ε*m) →
        (∀ y, |((crossingColumn G y).card:ℝ)-Δ| ≤ ε*m) →
        (∀ s < q, (X s).card = (Y s).card ∧ ((X s).card:ℝ) ≤ ε*m) →
        (∀ x, (((range q).filter fun i => x ∈ X i).card:ℝ) ≤ ε*m) →
        (∀ y, (((range q).filter fun i => y ∈ Y i).card:ℝ) ≤ ε*m) →
        ∃ H : CrossingMatchingHistory X Y (fun x y => (x,y) ∈ G) (range q),
          let r := ⌈(p*ν/4)*(m:ℝ)⌉₊
          let t := ⌈τ*(m:ℝ)⌉₊
          ∀ W : Finset L, t ≤ W.card → W.card+t ≤ m →
            W.card+r ≤ (univ.filter (fun y : R =>
              r ≤ (W.filter fun x => (x,y) ∈ G \ H.used).card)).card := by
  obtain ⟨ε,hε,hεHalf,hεα,N₁,hN₁,hMargins⟩ :=
    exists_crossing_packing_margins α γ p ν τ hα hγ hp hpγ hν hντ hτ
  have hpOne : p < 1 := by linarith only [hγOne,hpγ]
  obtain ⟨N₂,hSample⟩ := exists_crossing_packing_reserve.{u,v} p ν τ (α/2) ε
    hp hpOne hν (hν.le.trans hντ) (by positivity) hε
  refine ⟨ε,hε,max N₁ N₂,?_⟩
  intro L R _ _ m q Δ G X Y hN hL hR hΔ hQ hExp hGL hGR hOmit hAbsL hAbsR
  have hmNat : 0 < m := hN₁.trans ((le_max_left _ _).trans hN)
  have hm : (0:ℝ) < m := by exact_mod_cast hmNat
  have hUpper : Δ ≤ 2*m := by
    have hPos : 0 < Fintype.card L := hL.symm ▸ hmNat
    let x : L := (Fintype.card_pos_iff.mp hPos).some
    have hSize : ((crossingRow G x).card:ℝ) ≤ m := by
      rw [←hR]
      exact_mod_cast card_le_univ _
    have hE := mul_le_mul_of_nonneg_right hεHalf hm.le
    linarith only [hSize,hE,(abs_le.mp (hGL x)).1,hm]
  obtain ⟨M⟩ := hMargins m ((le_max_left _ _).trans hN) q Δ hΔ hUpper hQ
  have hMinL (x : L) : (α/2)*m ≤ ((crossingRow G x).card:ℝ) := by
    have he := mul_le_mul_of_nonneg_right hεα hm.le
    linarith only [hΔ,he,(abs_le.mp (hGL x)).1]
  have hMinR (y : R) : (α/2)*m ≤ ((crossingColumn G y).card:ℝ) := by
    have he := mul_le_mul_of_nonneg_right hεα hm.le
    linarith only [hΔ,he,(abs_le.mp (hGR y)).1]
  obtain ⟨P,hP,hRob,hPL,hPR⟩ := hSample m Δ G ((le_max_right _ _).trans hN)
    hL hR hExp hMinL hMinR hGL hGR
  let t := ⌈τ*(m:ℝ)⌉₊
  have hLeft (s : ℕ) (hs : s < q) (x : L) :
      t+(X s).card+2*M.sat+M.deficit s*(m/M.step+4)+M.cap ≤ (crossingRow P x).card := by
    have h := M.reserve s hs _ (hOmit s hs).2
    have he : p*Δ-2*ε*m ≤ ((crossingRow P x).card:ℝ) := by
      linarith only [(abs_le.mp (hPL x)).1]
    exact_mod_cast h.trans he
  have hRight (y : R) : t+M.cap ≤ (crossingColumn P y).card := by
    have he : p*Δ-2*ε*m ≤ ((crossingColumn P y).card:ℝ) := by
      linarith only [(abs_le.mp (hPR y)).1]
    exact_mod_cast M.reserve_right.trans he
  obtain ⟨H,_,_,_,hFin⟩ := exists_crossing_packing_of_sampled_reserve X Y G P
    m q M.cap M.sat M.r M.step t Δ p (ε*m) M.deficit M.bound
    hL hR (fun s hs => (hOmit s hs).1) hP (by positivity) hGL hGR
    (fun x => by simpa only [mul_assoc] using hPL x)
    (fun y => by simpa only [mul_assoc] using hPR y)
    (fun s hs => (hOmit s hs).2) hAbsL hAbsR M.step_pos
    (by
      have hR' : M.r+M.cap ≤ ⌈(p*ν/2)*(Fintype.card L:ℝ)⌉₊ := by rw [hL]; exact M.radius
      simpa only [hL] using hRob.integer_at (by positivity) _ hR')
    M.start M.saturated M.positive M.dense M.hall M.growth
    (fun s hs => M.room s hs _ (hOmit s hs).2)
    hLeft hRight
  have hrM : M.r = ⌈(p*ν/4)*(m:ℝ)⌉₊ := by
    rw [M.radius_eq]
    congr 1
    ring
  exact ⟨H,by simpa only [hrM] using hFin⟩

/-- When the degree identity of §5.1.6 holds, the packed crossing
matchings leave an ordinary remainder with the exact semidegree
required for absorption. -/
theorem exists_packing_with_balanced_ordinary_remainder (α γ p ν τ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) (hγOne : γ < 1) (hp : 0 < p) (hpγ : p < γ/8)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ < p*α/100) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ {L : Type u} {R : Type v} [Fintype L] [Fintype R]
        (m q r : ℕ) (G : Finset (L × R)) (X : ℕ → Finset L) (Y : ℕ → Finset R),
        N ≤ m → Fintype.card L = m → Fintype.card R = m →
        α*m ≤ ((q+2*r:ℕ):ℝ) → γ*m ≤ (2*r:ℕ) →
        CrossingExpandsReal G ν τ →
        (∀ x, (crossingRow G x).card+((range q).filter (fun i => x ∈ X i)).card = q+2*r) →
        (∀ y, (crossingColumn G y).card+((range q).filter (fun i => y ∈ Y i)).card = q+2*r) →
        (∀ s < q, (X s).card = (Y s).card ∧ ((X s).card:ℝ) ≤ ε*m) →
        (∀ x, (((range q).filter fun i => x ∈ X i).card:ℝ) ≤ ε*m) →
        (∀ y, (((range q).filter fun i => y ∈ Y i).card:ℝ) ≤ ε*m) →
        ∃ (H : CrossingMatchingHistory X Y (fun x y => (x,y) ∈ G) (range q))
          (D : Digraph (L ⊕ R)),
          DirectedRobustExpansion.IsOrientationOf D (crossingSimpleGraph (G \ H.used)) ∧
          ∀ v, DirectedRobustExpansion.inDegree D v = r ∧ DirectedRobustExpansion.outDegree D v = r := by
  obtain ⟨ε,hε,N,hPack⟩ := exists_chen_shan_crossing_matching_packing.{u,v} α γ p ν τ
    hα hγ hγOne hp hpγ hν hντ hτ
  refine ⟨ε,hε,N,?_⟩
  intro L R _ _ m q r G X Y hN hL hR hDense hRoom hExpand hLeft hRight hOmit hAbsL hAbsR
  let Δ : ℝ := ((q+2*r:ℕ):ℝ)
  have hQ : (q:ℝ) ≤ Δ-γ*m := by
    dsimp only [Δ]
    push_cast at hRoom ⊢
    linarith only [hRoom]
  have hError (a b : ℕ) (h : a+b = q+2*r) (hb : (b:ℝ) ≤ ε*m) :
      |(a:ℝ)-Δ| ≤ ε*m := by
    have he : (a:ℝ)+(b:ℝ) = Δ := by dsimp only [Δ]; exact_mod_cast h
    rw [show (a:ℝ)-Δ = -(b:ℝ) by linarith only [he],abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hb
  obtain ⟨H,_⟩ := hPack m q Δ G X Y hN hL hR hDense hQ hExpand
    (fun x => hError _ _ (hLeft x) (hAbsL x)) (fun y => hError _ _ (hRight y) (hAbsR y))
    hOmit hAbsL hAbsR
  obtain ⟨D,hD,hDegree⟩ := H.oriented_remainder r
    (fun x => by simpa only [card_range] using hLeft x)
    (fun y => by simpa only [card_range] using hRight y)
  exact ⟨H,D,hD,hDegree⟩

end OverfullWork.ChenShan
