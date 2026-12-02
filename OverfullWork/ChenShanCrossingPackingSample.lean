module

public import OverfullWork.ChenShanCrossingPackingCounts
public import OverfullWork.RealDirectedRobustExpansion

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion
open scoped Classical

universe u v

/-- Forward robust expansion of an edge set between equal shores.
The thresholds are measured in the order of the left shore. -/
def CrossingExpandsReal {L R : Type*} [Fintype L] [Fintype R]
    (G : Finset (L × R)) (ν τ : ℝ) : Prop :=
  ∀ S : Finset L, τ*(Fintype.card L:ℝ) ≤ (S.card:ℝ) →
    (S.card:ℝ) ≤ (1-τ)*(Fintype.card L:ℝ) →
    (S.card:ℝ)+ν*(Fintype.card L:ℝ) ≤
      ((univ.filter fun y : R =>
        ν*(Fintype.card L:ℝ) ≤ ((S.filter (fun x => (x,y) ∈ G)).card:ℝ)).card:ℝ)

/-- Convert the sampled expansion into any smaller integer reserve
radius. The source cutoff is rounded upward. -/
theorem CrossingExpandsReal.integer_at {L R : Type*} [Fintype L] [Fintype R]
    {G : Finset (L × R)} {ν τ : ℝ} (h : CrossingExpandsReal G ν τ) (hν : 0 ≤ ν)
    (r : ℕ) (hr : r ≤ ⌈ν*(Fintype.card L:ℝ)⌉₊) :
    ∀ S : Finset L, ⌈τ*(Fintype.card L:ℝ)⌉₊ ≤ S.card →
      S.card+⌈τ*(Fintype.card L:ℝ)⌉₊ ≤ Fintype.card L →
      S.card+r ≤ (univ.filter (fun y : R =>
        r ≤ (S.filter fun x => (x,y) ∈ G).card)).card := by
  intro S hLow hHigh
  have hLo : τ*(Fintype.card L:ℝ) ≤ S.card := Nat.ceil_le.mp hLow
  have hHi : (S.card:ℝ) ≤ (1-τ)*(Fintype.card L:ℝ) := by
    have hCast : (S.card:ℝ)+(⌈τ*(Fintype.card L:ℝ)⌉₊:ℝ) ≤ (Fintype.card L:ℝ) := by
      exact_mod_cast hHigh
    linarith only [hCast,Nat.le_ceil (τ*(Fintype.card L:ℝ))]
  have hGrow := h S hLo hHi
  let T : Finset R := univ.filter fun y : R =>
    ν*(Fintype.card L:ℝ) ≤ ((S.filter (fun x => (x,y) ∈ G)).card:ℝ)
  have hb : (S.card:ℝ)+ν*(Fintype.card L:ℝ) ≤ (T.card:ℝ) := hGrow
  have hCeil := Nat.ceil_le.mpr hb
  rw [add_comm,Nat.ceil_add_natCast (mul_nonneg hν (Nat.cast_nonneg _))] at hCeil
  have hSub : T ⊆ univ.filter (fun y : R =>
      r ≤ (S.filter fun x => (x,y) ∈ G).card) := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,hr.trans (Nat.ceil_le.mpr (mem_filter.mp hy).2)⟩
  have hT := card_le_card hSub
  omega

private theorem filter_card_of_equiv {L R : Type*} [Fintype L] [Fintype R]
    (e : L ≃ R) (p : L → Prop) (q : R → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x ↔ q (e x)) :
    (univ.filter p).card = (univ.filter q).card := by
  apply card_bij (fun x _ => e x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(h x).mp (mem_filter.mp hx).2⟩
  · intro x _ y _ he
    exact e.injective he
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(h x).mpr (mem_filter.mp hy).2⟩,rfl⟩

private theorem crossing_of_contracted {L R : Type*} [Fintype L] [Fintype R]
    (G : Finset (L × R)) (D : Digraph L) (e : L ≃ R)
    (h : ∀ x y, D.Adj x y ↔ (x,e y) ∈ G) :
    (∀ x, outDegree D x = (crossingRow G x).card) ∧
    (∀ y, inDegree D y = (crossingColumn G (e y)).card) ∧
    ∀ ν τ, IsRealRobust D ν τ ↔ CrossingExpandsReal G ν τ := by
  refine ⟨fun x => filter_card_of_equiv e _ _ (fun y => h x y),?_,?_⟩
  · intro y
    apply congrArg Finset.card
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_crossingColumn,h]
  · intro ν τ
    have hCard (S : Finset L) (y : L) : inNeighbours D S y =
        (S.filter (fun x => (x,e y) ∈ G)).card := by
      apply congrArg Finset.card
      ext x
      simp only [mem_filter,h]
    have hTest (S : Finset L) :
        (realNeighbourhood D ν S).card =
        (univ.filter fun y : R =>
          ν*(Fintype.card L:ℝ) ≤ ((S.filter (fun x => (x,y) ∈ G)).card:ℝ)).card := by
      exact filter_card_of_equiv e _ _ (fun y => by rw [hCard])
    constructor
    · intro hD S hLo hHi
      have he := hD S hLo hHi
      rwa [hTest] at he
    · intro hG S hLo hHi
      rw [hTest]
      exact hG S hLo hHi

/-- Step 1 of Theorem 3.15. Sample a reserve with the required
forward expansion and with degree error at most twice the host error.
Contracting an arbitrary pairing gives a single directed sampling
problem on one shore. -/
theorem exists_crossing_packing_reserve (p ν τ α ε : ℝ)
    (hp : 0 < p) (hpOne : p < 1) (hν : 0 < ν) (hτ : 0 ≤ τ)
    (hα : 0 < α) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {L : Type u} {R : Type v} [Fintype L] [Fintype R]
      (m : ℕ) (Δ : ℝ) (G : Finset (L × R)),
      N ≤ m → Fintype.card L = m → Fintype.card R = m →
      CrossingExpandsReal G ν τ →
      (∀ x, α*m ≤ ((crossingRow G x).card:ℝ)) →
      (∀ y, α*m ≤ ((crossingColumn G y).card:ℝ)) →
      (∀ x, |((crossingRow G x).card:ℝ)-Δ| ≤ ε*m) →
      (∀ y, |((crossingColumn G y).card:ℝ)-Δ| ≤ ε*m) →
      ∃ P ⊆ G, CrossingExpandsReal P (p*ν/2) τ ∧
        (∀ x, |((crossingRow P x).card:ℝ)-p*Δ| ≤ 2*ε*m) ∧
        (∀ y, |((crossingColumn P y).card:ℝ)-p*Δ| ≤ 2*ε*m) := by
  let η := ε/p
  have hη : 0 < η := div_pos hε hp
  have hScale : η*p = ε := div_mul_cancel₀ _ hp.ne'
  obtain ⟨N,hSample⟩ := DirectedRobustSplit.exists_real_relative_split.{u} p ν τ α η
    hp hpOne hν hτ hα hη
  refine ⟨N,?_⟩
  intro L R _ _ m Δ G hN hL hR hExpand hIn hOut hNomL hNomR
  let e : L ≃ R := Fintype.equivOfCardEq (hL.trans hR.symm)
  let D : Digraph L := ⟨fun x y => (x,e y) ∈ G⟩
  obtain ⟨hDOut,hDIn,hDE⟩ := crossing_of_contracted G D e (fun _ _ => Iff.rfl)
  obtain ⟨H,hHD,hHI,hHO,_,_,hHE,_⟩ := hSample D (by rwa [hL])
    ((hDE _ _).mpr hExpand) (fun y => by rw [hDIn,hL]; exact hOut (e y))
    (fun x => by rw [hDOut,hL]; exact hIn x)
  let P : Finset (L × R) := univ.filter (fun z => H.Adj z.1 (e.symm z.2))
  have hP (x : L) (y : L) : H.Adj x y ↔ (x,e y) ∈ P := by simp [P]
  obtain ⟨hPOut,hPIn,hPE⟩ := crossing_of_contracted P H e hP
  refine ⟨P,?_,(hPE _ _).mp hHE,?_,?_⟩
  · rintro ⟨x,y⟩ h
    have he := hHD (mem_filter.mp h).2
    change (x,e (e.symm y)) ∈ G at he
    rwa [e.apply_symm_apply] at he
  · intro x
    have he := (hHO x).le
    rw [hDOut,hPOut,hScale] at he
    have hCard : ((crossingRow G x).card:ℝ) ≤ m := by
      rw [← hR]
      exact_mod_cast card_le_univ _
    have hh := (abs_le.mp (hNomL x))
    have hP₁ := (abs_le.mp he)
    apply abs_le.mpr
    have hx := mul_le_mul_of_nonneg_left hCard hε.le
    have hy := mul_le_mul_of_nonneg_left hh.1 hp.le
    have hz := mul_le_mul_of_nonneg_left hh.2 hp.le
    have hMax := mul_le_mul_of_nonneg_right hpOne.le (by positivity : 0 ≤ ε*(m:ℝ))
    exact ⟨by linarith only [hP₁.1,hx,hy,hMax],by linarith only [hP₁.2,hx,hz,hMax]⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    have he := (hHI x).le
    rw [hDIn,hPIn,hScale] at he
    have hCard : ((crossingColumn G (e x)).card:ℝ) ≤ m := by
      rw [← hL]
      exact_mod_cast card_le_univ _
    have hh := (abs_le.mp (hNomR (e x)))
    have hP₁ := (abs_le.mp he)
    apply abs_le.mpr
    have hx := mul_le_mul_of_nonneg_left hCard hε.le
    have hy := mul_le_mul_of_nonneg_left hh.1 hp.le
    have hz := mul_le_mul_of_nonneg_left hh.2 hp.le
    have hMax := mul_le_mul_of_nonneg_right hpOne.le (by positivity : 0 ≤ ε*(m:ℝ))
    exact ⟨by linarith only [hP₁.1,hx,hy,hMax],by linarith only [hP₁.2,hx,hz,hMax]⟩

end OverfullWork.ChenShan
