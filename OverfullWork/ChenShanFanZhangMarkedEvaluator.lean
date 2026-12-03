module

public import OverfullWork.ChenShanFanZhangCatalogueScan

@[expose] public section

namespace OverfullWork.ChenShan.ThreeClassCertificate

private theorem maskCard_bit (b : Bool) (n : ℕ) : maskCard (Nat.bit b n) = b.toNat + maskCard n := by
  unfold maskCard
  rw [Nat.binaryRec_eq _ _ (Or.inl rfl)]

private theorem maskCard_eq_zero (m : ℕ) : maskCard m = 0 ↔ m = 0 := by
  rw [maskCard_eq_bitIndices_length, List.length_eq_zero_iff]
  constructor
  · intro h
    simpa [h] using (Nat.sum_map_two_pow_bitIndices (n := m)).symm
  · rintro rfl
    simp

private theorem maskCard_le_one (m : ℕ) : maskCard m ≤ 1 ↔ (m &&& (m-1)) = 0 := by
  induction m using Nat.binaryRec with
  | zero => simp [maskCard]
  | bit b n ih =>
    cases b
    · by_cases hn : n = 0
      · subst n
        simp [maskCard]
      · have hPred : Nat.bit false n - 1 = Nat.bit true (n-1) := by
          simp only [Nat.bit_true, Nat.bit_false]
          omega
        rw [hPred, Nat.land_bit, maskCard_bit, Bool.toNat_false, zero_add, ih]
        simp
    · have hPred : Nat.bit true n - 1 = Nat.bit false n := by
        change 2 * n + 1 - 1 = 2 * n
        omega
      rw [hPred, Nat.land_bit, maskCard_bit]
      simp [maskCard_eq_zero]

/-- Test compatibility without counting all the bits of each intersection. -/
def legalAwayFast (C : ℕ) (marks : Fin 4 → ℕ) (root : Fin 4) : Bool :=
  vertices.all (fun v =>
    let m := C &&& marks v
    v == root || (m &&& (m - 1)) == 0)

theorem legalAway_eq_fast (C : ℕ) (marks : Fin 4 → ℕ) (root : Fin 4) :
    legalAway C marks root = legalAwayFast C marks root := by
  unfold legalAway legalAwayFast
  congr 1
  funext v
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa using maskCard_le_one (C &&& marks v)

end OverfullWork.ChenShan.ThreeClassCertificate
