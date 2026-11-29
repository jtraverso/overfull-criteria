module

public import OverfullWork.ChenShanTransferToSpanningPartition
public import OverfullWork.ChenShanWalkCleaningBounds
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open scoped Classical

/-- The insertion bound after substituting the number of additional
vertices on one side of one label. The ceiling and the additive
allowance cost at most two. -/
theorem initial_insertion_cap_after_deficit (h deficit startCap : ℕ) (β : ℝ)
    (hh : 0 < h) (hβ : 0 < β)
    (hStart : startCap ≤ ⌈4*((3*h*deficit : ℕ):ℝ)/(β*h)⌉₊+1) :
    (startCap:ℝ) ≤ (12/β)*deficit+2 := by
  have hhR : (0:ℝ) < h := by exact_mod_cast hh
  have hEq : 4*((3*h*deficit : ℕ):ℝ)/(β*h) = (12/β)*deficit := by
    push_cast
    field_simp [hβ.ne',hhR.ne']
    ring
  rw [hEq] at hStart
  have hCeil := Nat.ceil_lt_add_one (show 0 ≤ (12/β)*deficit by positivity)
  exact le_of_lt (calc
    (startCap:ℝ) ≤ ((⌈(12/β)*deficit⌉₊:ℕ):ℝ)+1 := by exact_mod_cast hStart
    _ < (12/β)*deficit+2 := by linarith only [hCeil])

/-- A single finite choice bounds the transfer load and pays for the
marked visit. Here `ell` is the number of refined visits, `n` is the
size before cleaning and `clean` and `target` are the two divisible
coarse sizes within the label. The bound keeps the rounding term
separate from the relative cleaning and exceptional-set errors. -/
theorem marked_capacity_from_cleaning_and_congestion
    (n clean target k e ell h K r B startCap : ℕ)
    (β εexc εclean : ℝ) (hβ : 0 < β)
    (hk : 0 < k) (hh : 0 < h) (hell : 4 ≤ ell) (hclean : clean ≤ n)
    (hTotal : k*target = k*n+e) (hExceptional : (e:ℝ) ≤ εexc*k*n)
    (hLoss : ((n-clean:ℕ):ℝ) ≤ εclean*n+ell+1)
    (hDivOld : ell ∣ clean) (hDivNew : ell ∣ target) (hPath : h/r+3 ≤ B)
    (hStart : startCap ≤ ⌈4*((3*h*(target-clean) : ℕ):ℝ)/(β*h)⌉₊+1)
    (hError : 8*(3*(K:ℝ)*B+12/β+3)*ell*(εexc+εclean) ≤ 1)
    (hRound : 8*(3*(K:ℝ)*B+12/β+3)*ell*(ell+1) ≤ n)
    (hSize : 12*ell ≤ n) :
    let deficit := target-clean
    let c := 3*K*(h/r+3)*deficit+1+startCap+2*deficit
    ∃ m u : ℕ, clean = ell*m ∧ target = ell*(m+u) ∧ deficit = ell*u ∧
      0 < clean ∧ 4*c ≤ clean ∧ ell*u+c ≤ m+u := by
  intro deficit c
  let A : ℝ := 3*(K:ℝ)*B+12/β+3
  have hA : 1 ≤ A := by
    have hz : 0 ≤ 3*(K:ℝ)*B := by positivity
    have hp : 0 ≤ 12/β := by positivity
    dsimp [A]
    linarith
  have hEllR : (4:ℝ) ≤ ell := by exact_mod_cast hell
  have hEllPos : (0:ℝ) < ell := by linarith only [hEllR]
  have hSizeR : 12*(ell:ℝ) ≤ n := by exact_mod_cast hSize
  obtain ⟨ham,_,hDef⟩ := walk_cell_deficit_bound n clean target k e (n-clean) 0
    εexc hk hclean hTotal (by simp) hExceptional
  change (deficit:ℝ) ≤ εexc*n+(n-clean:ℕ)+(0:ℕ) at hDef
  simp only [Nat.cast_zero,add_zero] at hDef
  have hNet : (deficit:ℝ) ≤ (εexc+εclean)*n+ell+1 := by
    nlinarith only [hDef,hLoss]
  have hStartR := initial_insertion_cap_after_deficit h deficit startCap β hh hβ hStart
  have hPathR : ((h/r+3:ℕ):ℝ) ≤ B := by exact_mod_cast hPath
  have hC : (deficit:ℝ)+c ≤ A*deficit+3 := by
    have hCharge := mul_le_mul_of_nonneg_right hPathR
      (show 0 ≤ 3*(K:ℝ)*deficit by positivity)
    dsimp [c,A]
    push_cast at hCharge ⊢
    nlinarith only [hStartR,hCharge]
  have hQuarter : 4*A*ell*(deficit:ℝ) ≤ n := by
    change 8*A*ell*(εexc+εclean) ≤ 1 at hError
    change 8*A*ell*((ell:ℝ)+1) ≤ n at hRound
    have h₁ := mul_le_mul_of_nonneg_right hNet (show 0 ≤ 8*A*ell by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hError (show (0:ℝ) ≤ n by positivity)
    nlinarith only [h₁,h₂,hRound]
  have hD : 4*(deficit:ℝ) ≤ n := by
    have hAE : 1 ≤ A*(ell:ℝ) := one_le_mul_of_one_le_of_one_le hA (by linarith only [hEllR])
    have hm := mul_le_mul_of_nonneg_right hAE (show 0 ≤ 4*(deficit:ℝ) by positivity)
    nlinarith only [hm,hQuarter]
  have hTrim : (n:ℝ)-clean ≤ (deficit:ℝ) := by
    have hNum : n ≤ target := by
      have hn : k*n ≤ k*target := by omega
      exact Nat.le_of_mul_le_mul_left hn hk
    change (n:ℝ)-clean ≤ ((target-clean:ℕ):ℝ)
    rw [Nat.cast_sub ham]
    exact sub_le_sub_right (by exact_mod_cast hNum) _
  have hPay : ((deficit:ℝ)+c)*ell ≤ clean := by
    have hMult := mul_le_mul_of_nonneg_right hC hEllPos.le
    nlinarith only [hMult,hQuarter,hSizeR,hD,hTrim]
  obtain ⟨m,hm⟩ := hDivOld
  obtain ⟨M,hM⟩ := hDivNew
  have hEllNat : 0 < ell := by omega
  have hOrder : m ≤ M := by
    have hMul : ell*m ≤ ell*M := by rwa [←hm,←hM]
    exact Nat.le_of_mul_le_mul_left hMul hEllNat
  let u := M-m
  have hu : m+u=M := Nat.add_sub_of_le hOrder
  have hDefEq : deficit = ell*u := by
    change target-clean = ell*u
    rw [hM,hm,Nat.mul_sub_left_distrib]
  have hMarked : deficit+c ≤ m := by
    have hPayNat : (deficit+c)*ell ≤ clean := by exact_mod_cast hPay
    apply Nat.le_of_mul_le_mul_right _ hEllNat
    simpa only [hm,Nat.mul_comm ell m] using hPayNat
  have hcCoarse : 4*c ≤ clean := by
    rw [hm]
    exact Nat.mul_le_mul hell (by omega)
  have hPos : 0 < clean := by
    have hLower : (0:ℝ) < clean := by nlinarith only [hD,hTrim,hSizeR,hEllR]
    exact_mod_cast hLower
  exact ⟨m,u,hm,by rw [hu]; exact hM,hDefEq,hPos,hcCoarse,by rw [←hDefEq]; omega⟩

/-- The tolerances and order threshold can be fixed before the
cluster sizes and the number of base clusters are known. -/
theorem exists_marked_capacity_tolerances (K B ell : ℕ) (β : ℝ)
    (hβ : 0 < β) (hell : 4 ≤ ell) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ (n : ℕ) (εexc εclean : ℝ),
      N ≤ n → εexc ≤ η → εclean ≤ η →
      8*(3*(K:ℝ)*B+12/β+3)*ell*(εexc+εclean) ≤ 1 ∧
      8*(3*(K:ℝ)*B+12/β+3)*ell*(ell+1) ≤ n ∧ 12*ell ≤ n := by
  let A : ℝ := 3*(K:ℝ)*B+12/β+3
  let C := 8*A*ell
  have hEll : (0:ℝ) < ell := by exact_mod_cast (show 0 < ell by omega)
  have hC : 0 < C := by dsimp [C,A]; positivity
  let η := 1/(2*C)
  have hη : 0 < η := by dsimp [η]; positivity
  let N := max (⌈C*((ell:ℝ)+1)⌉₊) (12*ell)
  refine ⟨η,hη,N,?_⟩
  intro n εexc εclean hn he hc
  have h₁ : C*(εexc+εclean) ≤ C*(2*η) :=
    mul_le_mul_of_nonneg_left (by linarith only [he,hc]) hC.le
  have h₂ : C*(2*η) = 1 := by
    dsimp [η]
    field_simp [hC.ne']
  have hN₁ : ⌈C*((ell:ℝ)+1)⌉₊ ≤ n := (le_max_left _ _).trans hn
  have hN₂ : 12*ell ≤ n := (le_max_right _ _).trans hn
  have hRound : C*((ell:ℝ)+1) ≤ n := by
    have hCast : (⌈C*((ell:ℝ)+1)⌉₊:ℝ) ≤ n := by exact_mod_cast hN₁
    exact (Nat.le_ceil _).trans hCast
  exact ⟨h₁.trans_eq h₂,hRound,hN₂⟩

end OverfullWork.ChenShan
