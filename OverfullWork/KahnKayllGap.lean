module

public import OverfullWork.KahnKayllDeletion
import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

private theorem exists_empty_ordered_interval (B : Finset ℝ) (m : ℕ)
    (hB : B.card < m) (lo hi : Fin m → ℝ)
    (hSep : ∀ i j, i < j → hi j ≤ lo i) :
    ∃ i : Fin m, ∀ b ∈ B, b < lo i ∨ hi i ≤ b := by
  by_contra! h
  choose v hV hLower hUpper using h
  let f (i : Fin m) : ↥B := ⟨v i,hV i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hEq : v i = v j := congrArg Subtype.val hij
    have hOrder (a b : Fin m) (hab : a < b) (hv : v a = v b) : False :=
      (not_lt_of_ge ((hLower a).trans_eq hv)) ((hUpper b).trans_le (hSep a b hab))
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact (hOrder i j hij hEq).elim
    · rfl
    · exact (hOrder j i hij hEq.symm).elim
  have hCard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin,Fintype.card_coe] at hCard
  omega

/-- With cubically separated levels, the same gap makes both the lower
endpoint and the ratio of the lower endpoint to the squared upper
endpoint small. The lower endpoint stays uniformly positive. -/
theorem exists_empty_cubic_interval (B : Finset ℝ) (m : ℕ)
    (hB : B.card < m) (s : ℝ) (hs : 0 < s) (hs₁ : s < 1) :
    ∃ b : ℝ, s^(3^(m-1)) ≤ b ∧ b ≤ s ∧ ∀ v ∈ B, v < b^3 ∨ b ≤ v := by
  let level (j : ℕ) := s^(3^j)
  have hMono (i j : ℕ) (h : i ≤ j) : level j ≤ level i :=
    pow_le_pow_of_le_one hs.le hs₁.le (pow_le_pow_right₀ (by norm_num) h)
  obtain ⟨i,hi⟩ := exists_empty_ordered_interval B m hB
    (fun i => level (i.val+1)) (fun i => level i.val)
    (fun i j hij => hMono _ _ (Nat.succ_le_of_lt hij))
  have hCube : level (i.val+1) = (level i.val)^3 := by
    change s^(3^(i.val+1) : ℕ) = (s^(3^i.val : ℕ))^3
    rw [pow_succ (3 : ℕ),pow_mul]
  refine ⟨level i.val,hMono _ _ (by omega),?_,?_⟩
  · simpa [level] using hMono 0 i.val (Nat.zero_le _)
  · simpa only [hCube] using hi

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The scale selection at (23) of Kahn–Kayll. One gap works for
every partner of the query vertex whose joint vacancy is small. -/
theorem exists_joint_vacancy_gap (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (U : Finset G.edgeSet) (δ s₀ : ℝ)
    (hδ : 0 < δ) (hs₀ : 0 < s₀) (hs₁ : s₀ < 1) (hs : s₀ ≤ δ^2/2)
    (hVac : ∀ v, δ ≤ vacancy G a U v) (x : V) :
    let s := δ^2/2
    let N := ⌈2/δ⌉₊
    let Z := insert x (univ.filter fun y => jointVacancy G a U x y < s)
    ∃ b, s₀^(3^(N^2)) ≤ b ∧ b ≤ s₀ ∧
      ∀ y ∈ Z, ∀ z, jointVacancy G a U y z < b^3 ∨ b ≤ jointVacancy G a U y z := by
  intro s N Z
  let Zs (y : V) := insert y (univ.filter fun z => jointVacancy G a U y z < s)
  let B := Z.biUnion fun y => (Zs y).image (jointVacancy G a U y)
  have hZ (y : V) : (Zs y).card ≤ N := by
    have h : ((Zs y).card : ℝ) ≤ (N : ℝ) :=
      (card_small_joint_vacancy G a ha U δ hδ hVac y).le.trans (Nat.le_ceil _)
    exact_mod_cast h
  have hB : B.card < N^2+1 := by
    have hb : B.card ≤ Z.card*N := card_biUnion_le_card_mul _ _ _ (fun y _ =>
      card_image_le.trans (hZ y))
    have hc : Z.card*N ≤ N^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (hZ x)
    omega
  obtain ⟨b,hb,ht,hGap⟩ := exists_empty_cubic_interval B _ hB s₀ hs₀ hs₁
  refine ⟨b,by simpa only [Nat.add_sub_cancel] using hb,ht,?_⟩
  intro y hy z
  by_cases hz : z ∈ Zs y
  · exact hGap _ (mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ hz⟩)
  · have hLarge : s ≤ jointVacancy G a U y z := by
      by_contra! hsmall
      exact hz (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hsmall⟩))
    exact Or.inr (ht.trans (hs.trans hLarge))

end OverfullWork.Kahn
