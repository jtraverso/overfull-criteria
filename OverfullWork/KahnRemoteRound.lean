module

public import OverfullWork.KahnProductConditioning

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

section RemoteAssignments

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

/-- Conditional assignment law at an edge. The value `none` records that
no color sampled the edge. Each sampling color otherwise has the same share. -/
noncomputable def uniformAssignmentMass (sample : Finset C) : Option C → ℝ
  | none => if sample = ∅ then 1 else 0
  | some c => if c ∈ sample then 1/(sample.card:ℝ) else 0

theorem uniformAssignmentMass_sum (sample : Finset C) :
    ∑ c : Option C, uniformAssignmentMass sample c = 1 := by
  rw [Fintype.sum_option]
  by_cases h : sample = ∅
  · simp [h,uniformAssignmentMass]
  · have hc : (sample.card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
    simp only [uniformAssignmentMass,h,ite_false,zero_add,← sum_filter,filter_mem_eq_inter,
      univ_inter,sum_const,nsmul_eq_mul]
    exact mul_one_div_cancel hc

/-- A fixed partial assignment has the product of the corresponding
edge likelihoods, with every unobserved edge summed out. -/
theorem uniformAssignment_restriction_mass (sample : I → Finset C)
    (S : Finset I) (t : I → Option C) :
    (∑ y : I → Option C, if ∀ i ∈ S, y i = t i
      then ∏ i, uniformAssignmentMass (sample i) (y i) else 0) =
      ∏ i ∈ S, uniformAssignmentMass (sample i) (t i) := by
  rw [product_restriction_mass (A := fun _ : I => Option C)
    (fun i => uniformAssignmentMass (sample i)) (fun i y => i ∈ S → y = t i)]
  have hOne (i : I) :
      (∑ y : Option C, if i ∈ S → y = t i then uniformAssignmentMass (sample i) y else 0) =
      if i ∈ S then uniformAssignmentMass (sample i) (t i) else 1 := by
    by_cases hi : i ∈ S
    · simp only [hi,true_implies,ite_true]
      rw [sum_eq_single (t i)]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    · simpa only [hi,false_implies,ite_true,ite_false] using uniformAssignmentMass_sum (sample i)
  simp_rw [hOne]
  rw [prod_ite,filter_mem_eq_inter,univ_inter,prod_const_one,mul_one]

variable {Ω : Type*} [Fintype Ω]

/-- After fixing the distant sampled-color sets, a compatible distant
assignment has constant likelihood. For any disjoint local assignment
pattern, the constant cancels from its conditional mass and from every
joint test depending on the sampled matchings. -/
theorem remote_assignment_cancels (w X : Ω → ℝ)
    (sample : Ω → I → Finset C) (P : Ω → Prop) [DecidablePred P]
    (R L : Finset I) (hRL : Disjoint R L)
    (remoteSample : I → Finset C) (t : I → Option C)
    (hSample : ∀ x, P x → ∀ i ∈ R, sample x i = remoteSample i)
    (hTie : (∏ i ∈ R, uniformAssignmentMass (remoteSample i) (t i)) ≠ 0) :
    let mass := fun (x : Ω) (y : I → Option C) =>
      w x*∏ i, uniformAssignmentMass (sample x i) (y i)
    (∑ x, ∑ y, if P x ∧ (∀ i ∈ R, y i = t i) ∧ (∀ i ∈ L, y i = t i)
        then mass x y*X x else 0) /
      (∑ x, ∑ y, if P x ∧ (∀ i ∈ R, y i = t i) then mass x y else 0) =
      (∑ x, if P x then w x*X x*(∏ i ∈ L, uniformAssignmentMass (sample x i) (t i)) else 0) /
        (∑ x, if P x then w x else 0) := by
  intro mass
  let a := ∏ i ∈ R, uniformAssignmentMass (remoteSample i) (t i)
  have hBoth (y : I → Option C) :
      (∀ i ∈ R ∪ L, y i = t i) ↔ (∀ i ∈ R, y i = t i) ∧ (∀ i ∈ L, y i = t i) := by
    simp only [mem_union,or_imp,forall_and]
  have hRemote (x : Ω) (hx : P x) :
      (∏ i ∈ R, uniformAssignmentMass (sample x i) (t i)) = a := by
    exact prod_congr rfl fun i hi => by rw [hSample x hx i hi]
  have hNum (x : Ω) :
      (∑ y, if P x ∧ (∀ i ∈ R, y i = t i) ∧ (∀ i ∈ L, y i = t i)
        then mass x y*X x else 0) =
        a*(if P x then w x*X x*(∏ i ∈ L, uniformAssignmentMass (sample x i) (t i)) else 0) := by
    by_cases hx : P x
    · simp only [hx,true_and,ite_true,← hBoth,mass]
      have hTerm (y : I → Option C) :
          (if ∀ i ∈ R ∪ L, y i = t i
            then w x*(∏ i, uniformAssignmentMass (sample x i) (y i))*X x else 0) =
          (w x*X x)*(if ∀ i ∈ R ∪ L, y i = t i
            then ∏ i, uniformAssignmentMass (sample x i) (y i) else 0) := by
        split <;> ring
      simp_rw [hTerm]
      rw [← mul_sum,uniformAssignment_restriction_mass,prod_union hRL,hRemote x hx]
      ring
    · simp [hx]
  have hDen (x : Ω) :
      (∑ y, if P x ∧ (∀ i ∈ R, y i = t i) then mass x y else 0) =
        a*(if P x then w x else 0) := by
    by_cases hx : P x
    · simp only [hx,true_and,ite_true,mass]
      have hTerm (y : I → Option C) :
          (if ∀ i ∈ R, y i = t i then w x*∏ i, uniformAssignmentMass (sample x i) (y i) else 0) =
          w x*(if ∀ i ∈ R, y i = t i then ∏ i, uniformAssignmentMass (sample x i) (y i) else 0) := by
        split <;> simp_all
      simp_rw [hTerm]
      rw [← mul_sum,uniformAssignment_restriction_mass,hRemote x hx,mul_comm]
    · simp [hx]
  simp_rw [hNum,hDen,← mul_sum]
  exact mul_div_mul_left _ _ hTie

variable {A : C → Type*} [∀ c, Fintype (A c)]

/-- The law on a local assignment pattern after remote samples and
assignments are fixed. The colors are sampled from separate conditional
laws, and the local tie probabilities are unchanged. -/
theorem product_round_conditioned_on_remote
    (q : ∀ c, A c → ℝ) (hit : ∀ c, A c → I → Prop)
    [∀ c a i, Decidable (hit c a i)]
    (R L : Finset I) (hRL : Disjoint R L)
    (remoteSample : I → Finset C) (t : I → Option C)
    (hTie : (∏ i ∈ R, uniformAssignmentMass (remoteSample i) (t i)) ≠ 0)
    (X : (∀ c, A c) → ℝ)
    (hMass : ∀ c, 0 < ∑ a, if ∀ i ∈ R, hit c a i ↔ c ∈ remoteSample i
      then q c a else 0) :
    let P := fun c a => ∀ i ∈ R, hit c a i ↔ c ∈ remoteSample i
    let sample := fun (x : ∀ c, A c) i => univ.filter (fun c => hit c (x c) i)
    let p := fun c a => (if P c a then q c a else 0) / (∑ b, if P c b then q c b else 0)
    let Q := fun (x : ∀ c, A c) (y : I → Option C) =>
      (∀ c, P c (x c)) ∧ (∀ i ∈ R, y i = t i)
    let mass := fun (x : ∀ c, A c) (y : I → Option C) =>
      (∏ c, q c (x c)) * ∏ i, uniformAssignmentMass (sample x i) (y i)
    (∑ x, ∑ y, if Q x y ∧ (∀ i ∈ L, y i = t i) then mass x y*X x else 0) /
      (∑ x, ∑ y, if Q x y then mass x y else 0) =
      productMean p (fun x => X x * ∏ i ∈ L, uniformAssignmentMass (sample x i) (t i)) := by
  intro P sample p Q mass
  have hSample (x : ∀ c, A c) (hx : ∀ c, P c (x c)) (i : I) (hi : i ∈ R) :
      sample x i = remoteSample i := by
    ext c
    exact (by simpa only [sample,mem_filter,mem_univ,true_and] using hx c i hi)
  have hCancel := remote_assignment_cancels (fun x : ∀ c, A c => ∏ c, q c (x c))
    X sample (fun x => ∀ c, P c (x c)) R L hRL remoteSample t hSample hTie
  have hCond := (product_condition_on_restrictions q P hMass).2.2
    (fun x => X x * ∏ i ∈ L, uniformAssignmentMass (sample x i) (t i))
  simpa only [Q,mass,and_assoc,mul_assoc] using hCancel.trans (by
    simpa only [mul_assoc] using hCond.symm)

end RemoteAssignments

end OverfullWork.Kahn
