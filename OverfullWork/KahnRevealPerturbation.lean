module

public import OverfullWork.KahnPerturbation

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- The support after revealing the membership of marked edges
in a fixed matching, with possible extra bans on sampled edges. -/
noncomputable def revealedSupport (G : SimpleGraph V) (S M R extra : Finset G.edgeSet) :
    Finset G.edgeSet :=
  residual (edgeConflict G) (S \ ((R \ M) ∪ extra)) (M ∩ R)

private theorem revealedSupport_subset (G : SimpleGraph V) (S M R extra : Finset G.edgeSet) :
    revealedSupport G S M R extra ⊆ S :=
  (filter_subset _ _).trans (sdiff_subset.trans sdiff_subset)

/-- Indicator that the two reveal masks mark an edge differently. -/
noncomputable def revealMismatch (G : SimpleGraph V) (R I : Finset G.edgeSet)
    (e : G.edgeSet) : ℝ := if (e ∈ R ↔ e ∈ I) then 0 else 1

/-- Local discrepancies are paid for by the mark on the edge, the
marks on sampled edges touching it, and the possible extra ban if
the edge itself belongs to the sample. -/
noncomputable def revealCost (G : SimpleGraph V) (M R I : Finset G.edgeSet)
    (e : G.edgeSet) : ℝ :=
  revealMismatch G R I e +
    (∑ f ∈ M.filter (fun f => edgeConflict G f e), revealMismatch G R I f) +
    (if e ∈ M then 1 else 0)

private theorem mismatch_nonneg (G : SimpleGraph V) (R I : Finset G.edgeSet) (e : G.edgeSet) :
    0 ≤ revealMismatch G R I e := by unfold revealMismatch; split <;> norm_num

private theorem revealCost_nonneg (G : SimpleGraph V) (M R I : Finset G.edgeSet) (e : G.edgeSet) :
    0 ≤ revealCost G M R I e := by
  unfold revealCost
  exact add_nonneg (add_nonneg (mismatch_nonneg G R I e)
    (sum_nonneg fun f _ => mismatch_nonneg G R I f)) (by split <;> norm_num)

/-- The real and ideal support agree on an edge whenever its local
cost is zero. Extra bans can affect only the sampled matching. -/
theorem revealedSupport_agreement (G : SimpleGraph V) (S M R I extra : Finset G.edgeSet)
    (hExtra : extra ⊆ M) (e : G.edgeSet) :
    (e ∈ revealedSupport G S M R extra ↔ e ∈ revealedSupport G S M I ∅) ∨
      1 ≤ revealCost G M R I e := by
  have hSum : 0 ≤ ∑ f ∈ M.filter (fun f => edgeConflict G f e), revealMismatch G R I f :=
    sum_nonneg fun f _ => mismatch_nonneg G R I f
  by_cases heM : e ∈ M
  · right
    simp only [revealCost,heM,ite_true]
    linarith only [hSum,mismatch_nonneg G R I e]
  by_cases he : e ∈ R ↔ e ∈ I
  · by_cases hNeighbor : ∀ f ∈ M.filter (fun f => edgeConflict G f e), (f ∈ R ↔ f ∈ I)
    · left
      have hExtraE : e ∉ extra := fun h => heM (hExtra h)
      have hAvoid : (∀ f ∈ M ∩ R, ¬edgeConflict G f e) ↔
          (∀ f ∈ M ∩ I, ¬edgeConflict G f e) := by
        constructor
        · intro h f hf hConflict
          obtain ⟨hfM,hfI⟩ := mem_inter.mp hf
          have hfR := (hNeighbor f (mem_filter.mpr ⟨hfM,hConflict⟩)).mpr hfI
          exact h f (mem_inter.mpr ⟨hfM,hfR⟩) hConflict
        · intro h f hf hConflict
          obtain ⟨hfM,hfR⟩ := mem_inter.mp hf
          have hfI := (hNeighbor f (mem_filter.mpr ⟨hfM,hConflict⟩)).mp hfR
          exact h f (mem_inter.mpr ⟨hfM,hfI⟩) hConflict
      have hNotR : e ∉ M ∩ R := fun hm => heM (mem_inter.mp hm).1
      have hNotI : e ∉ M ∩ I := fun hm => heM (mem_inter.mp hm).1
      simp only [revealedSupport,residual,mem_filter,mem_sdiff,mem_union,
        heM,hNotR,hNotI,hExtraE,notMem_empty,not_false_eq_true,and_true,or_false,hAvoid,he]
    · right
      push Not at hNeighbor
      obtain ⟨f,hf,hErr⟩ := hNeighbor
      have hOne := single_le_sum (s := M.filter (fun f => edgeConflict G f e))
        (f := revealMismatch G R I) (fun z _ => mismatch_nonneg G R I z) hf
      have hOne' : revealMismatch G R I f = 1 := by
        unfold revealMismatch
        exact ite_eq_right (by tauto)
      rw [hOne'] at hOne
      simp only [revealCost,revealMismatch,he,heM,ite_true,ite_false,zero_add,add_zero]
      exact hOne
  · right
    have hVal : revealMismatch G R I e = 1 := by
      unfold revealMismatch
      exact ite_eq_right he
    simp only [revealCost,hVal,heM,ite_false,add_zero]
    linarith only [hSum]

private theorem matching_one_incident (G : SimpleGraph V) (S M : Finset G.edgeSet)
    (hM : M ∈ matchings (edgeConflict G) S) (v : V) :
    (incidentEdges G M v).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  by_contra hne
  exact (mem_matchings.mp hM).2 (mem_filter.mp he).1 (mem_filter.mp hf).1 hne
    ⟨v,(mem_filter.mp he).2,(mem_filter.mp hf).2⟩

private theorem matching_two_conflicts (G : SimpleGraph V) (S M : Finset G.edgeSet)
    (hM : M ∈ matchings (edgeConflict G) S) (e : G.edgeSet) :
    (M.filter (fun f => edgeConflict G f e)).card ≤ 2 := by
  rcases e with ⟨e,hE⟩
  induction e using Sym2.inductionOn with
  | hf v w =>
    have hSub : M.filter (fun f => edgeConflict G f (⟨s(v,w),hE⟩ : G.edgeSet)) ⊆
        incidentEdges G M v ∪ incidentEdges G M w := by
      intro f hf
      obtain ⟨hfM,x,hxf,hxe⟩ := mem_filter.mp hf
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hfM,hxf⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hfM,hxf⟩)
    have h := (card_le_card hSub).trans (card_union_le _ _)
    have hV := matching_one_incident G S M hM v
    have hW := matching_one_incident G S M hM w
    omega


/-- The weighted marginal comparison for the two actual forms of
revealed support in §7. A disagreement probability `ε` per edge and
an activity cap `b` on sampled edges pay the local budget
`3*ε*K+b`, because the fixed sample is a matching. -/
theorem expected_marginal_perturbation_of_reveals {Ω : Type*} [Fintype Ω]
    (G : SimpleGraph V) (S M : Finset G.edgeSet) (hM : M ∈ matchings (edgeConflict G) S)
    (activity : G.edgeSet → ℝ) (hAct : ∀ f, 0 ≤ activity f) (K b ε : ℝ)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (hε : 0 ≤ ε) (hS : IncidentActivityBound G activity S K)
    (hCap : ∀ f ∈ M, activity f ≤ b) (r : ℕ) (hr : 0 < r)
    (q : Ω → ℝ) (hq : ∀ x, 0 ≤ q x) (hNorm : ∑ x, q x = 1)
    (R I extra : Ω → Finset G.edgeSet) (hExtra : ∀ x, extra x ⊆ M)
    (e : G.edgeSet) (he : e ∈ S) (hOut : e ∉ M) (v : V) (hv : v ∈ e.val)
    (hErr : ∀ f ∈ S, (∃ root ∈ e.val, ∃ z ∈ f.val, G.edist root z < ((r+1:ℕ):ℕ∞)) →
      (∑ x, q x*revealMismatch G (R x) (I x) f) ≤ ε) :
    (∑ x, q x*|marginal (edgeConflict G) activity (revealedSupport G S M (R x) (extra x)) e-
      marginal (edgeConflict G) activity (revealedSupport G S M (I x) ∅) e|) ≤
      activity e*(3*ε+4*(K*(K/(1+K))^r)+2*(3*ε*K+b)*(∑ i ∈ range r, K^i)) := by
  let d (x : Ω) (f : G.edgeSet) := revealCost G M (R x) (I x) f
  let D (f : G.edgeSet) := ∑ x, q x*d x f
  let B := 3*ε*K+b
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hMS := (mem_matchings.mp hM).1
  have hCost (f : G.edgeSet) (hf : f ∈ S)
      (hNear : ∃ root ∈ e.val, ∀ z ∈ f.val, G.edist root z < ((r+1:ℕ):ℕ∞)) :
      D f ≤ 3*ε+(if f ∈ M then 1 else 0) := by
    obtain ⟨root,hroot,hNear⟩ := hNear
    obtain ⟨z,hz⟩ : ∃ z, z ∈ f.val := by
      induction f.val using Sym2.inductionOn with
      | hf w y => exact ⟨w,Sym2.mem_iff.mpr (Or.inl rfl)⟩
    have hF := hErr f hf ⟨root,hroot,z,hz,hNear z hz⟩
    let C := M.filter (fun z => edgeConflict G z f)
    change (∑ x, q x*(revealMismatch G (R x) (I x) f+
      (∑ z ∈ C, revealMismatch G (R x) (I x) z)+(if f ∈ M then 1 else 0))) ≤ _
    simp_rw [mul_add,sum_add_distrib]
    rw [← sum_mul,hNorm,one_mul]
    have hSwap : (∑ x, q x*∑ z ∈ C, revealMismatch G (R x) (I x) z) =
        ∑ z ∈ C, ∑ x, q x*revealMismatch G (R x) (I x) z := by
      simp_rw [mul_sum]
      rw [sum_comm]
    rw [hSwap]
    have hSum : (∑ z ∈ C, ∑ x, q x*revealMismatch G (R x) (I x) z) ≤ 2*ε := by
      calc
        _ ≤ ∑ _z ∈ C, ε := by
          apply sum_le_sum
          intro a ha
          obtain ⟨haM,z,hza,hzf⟩ := mem_filter.mp ha
          exact hErr a (hMS haM) ⟨root,hroot,z,hza,hNear z hzf⟩
        _ = (C.card:ℝ)*ε := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast matching_two_conflicts G S M hM f) hε
    linarith only [hF,hSum]
  have hLocal (root : V) (hroot : root ∈ e.val) (u : V) (hu : G.edist root u < r) : (∑ f ∈ incidentEdges G S u, activity f*D f) ≤ B := by
    have hSample : (∑ f ∈ incidentEdges G S u, activity f*(if f ∈ M then 1 else 0)) ≤ b := by
      have hEq : (incidentEdges G S u).filter (fun f => f ∈ M) = incidentEdges G M u := by
        ext f
        simp only [incidentEdges,mem_filter]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hMS h.1,h.2⟩,h.1⟩⟩
      have hPay : (∑ f ∈ incidentEdges G M u, activity f) ≤ b := by
        calc
          _ ≤ ∑ _f ∈ incidentEdges G M u, b := sum_le_sum fun f hf => hCap f (mem_filter.mp hf).1
          _ = ((incidentEdges G M u).card:ℝ)*b := by simp
          _ ≤ _ := by
            have hCard : ((incidentEdges G M u).card:ℝ) ≤ 1 := by
              exact_mod_cast matching_one_incident G S M hM u
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hCard hb
      simpa only [sum_filter,mul_ite,mul_one,mul_zero] using
        (show (∑ f ∈ (incidentEdges G S u).filter (fun f => f ∈ M), activity f) ≤ b from hEq.symm ▸ hPay)
    calc
      _ ≤ ∑ f ∈ incidentEdges G S u, activity f*(3*ε+(if f ∈ M then 1 else 0)) :=
        sum_le_sum fun f hf => mul_le_mul_of_nonneg_left
          (hCost f (mem_filter.mp hf).1 ⟨root,hroot,endpoints_close G root u r f (mem_filter.mp hf).2 hu⟩)
          (hAct f)
      _ ≤ _ := by
        simp_rw [mul_add,sum_add_distrib]
        rw [← sum_mul]
        have hDegree := mul_le_mul_of_nonneg_right (hS u) (show 0 ≤ 3*ε by positivity)
        dsimp only [B]
        linarith only [hDegree,hSample]
  have hApply := expected_marginal_perturbation G S activity hAct K B hK hB hS r q hq hNorm
    (fun x => revealedSupport G S M (R x) (extra x)) (fun x => revealedSupport G S M (I x) ∅)
    d (fun x => revealCost_nonneg G M (R x) (I x))
    (fun x => revealedSupport_subset G S M (R x) (extra x))
    (fun x => revealedSupport_subset G S M (I x) ∅)
    (fun x f _ => revealedSupport_agreement G S M (R x) (I x) (extra x) (hExtra x) f)
    e he v hv hLocal
  refine hApply.trans (mul_le_mul_of_nonneg_left ?_ (hAct e))
  have hSelf : G.edist v v < r := by simpa using hr
  have hNearE : ∃ root ∈ e.val, ∀ z ∈ e.val, G.edist root z < ((r+1:ℕ):ℕ∞) :=
    ⟨v,hv,endpoints_close G v v r e hv hSelf⟩
  have hE : D e ≤ 3*ε := by simpa [hOut] using hCost e he hNearE
  change D e+4*(K*(K/(1+K))^r)+2*B*(∑ i ∈ range r, K^i) ≤ _
  dsimp only [B]
  linarith only [hE]


/-- The weighted Markov step converting the expected perturbation
into a bound on the probability of a bad coupling. -/
theorem activity_scaled_tail {Ω : Type*} [Fintype Ω]
    (q Y : Ω → ℝ) (hq : ∀ x, 0 ≤ q x) (hY : ∀ x, 0 ≤ Y x)
    (a η b : ℝ) (ha : 0 < a) (hη : 0 < η)
    (hMean : ∑ x, q x*Y x ≤ a*b) :
    (∑ x, if a*η < Y x then q x else 0) ≤ b/η := by
  apply (le_div_iff₀ hη).mpr
  apply (le_of_mul_le_mul_left ?_ ha)
  have hPay (x : Ω) : (if a*η < Y x then q x else 0)*(a*η) ≤ q x*Y x := by
    by_cases hx : a*η < Y x
    · rw [ite_eq_left hx]
      exact mul_le_mul_of_nonneg_left hx.le (hq x)
    · rw [ite_eq_right hx,zero_mul]
      exact mul_nonneg (hq x) (hY x)
  have hBound := (sum_le_sum (fun x (_ : x ∈ univ) => hPay x)).trans hMean
  rw [← sum_mul] at hBound
  convert hBound using 1
  ring

/-- The perturbation budget can be made small before the host is
chosen. First fix the depth, then reduce the mismatch tolerance and
the activity bound on the sampled edges. -/
theorem exists_reveal_perturbation_margins (K α : ℝ) (hK : 0 < K) (hα : 0 < α) :
    ∃ r : ℕ, 0 < r ∧ ∃ ε₀ > (0:ℝ), ∃ b₀ > (0:ℝ), ∀ ε b : ℝ, ε ≤ ε₀ → b ≤ b₀ →
      3*ε+4*(K*(K/(1+K))^r)+2*(3*ε*K+b)*(∑ i ∈ range r, K^i) < α := by
  have hBase : K/(1+K) < 1 := (div_lt_one (show 0 < 1+K by positivity)).mpr (by linarith only)
  have hBase₀ : 0 ≤ K/(1+K) := by positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < α/(8*K) by positivity) hBase
  let r := n+1
  have hR : (K/(1+K))^r < α/(8*K) := by
    dsimp [r]
    rw [pow_succ]
    have hPow : (K/(1+K))^n*(K/(1+K)) ≤ (K/(1+K))^n := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hBase.le (pow_nonneg hBase₀ n)
    exact hPow.trans_lt hn
  have hTail : 4*(K*(K/(1+K))^r) < α/2 := by
    have h := (lt_div_iff₀ (show 0 < 8*K by positivity)).mp hR
    linarith only [h]
  let S := ∑ i ∈ range r, K^i
  have hS : 0 ≤ S := sum_nonneg fun i _ => pow_nonneg hK.le i
  let ε₀ := α/(4*(3+6*K*S))
  let b₀ := α/(4*(1+2*S))
  have hE : 0 < 3+6*K*S := by positivity
  have hB : 0 < 1+2*S := by positivity
  refine ⟨r,Nat.succ_pos _,ε₀,by dsimp [ε₀]; positivity,b₀,by dsimp [b₀]; positivity,?_⟩
  intro ε b hε hb
  have hPayE : ε*(3+6*K*S) ≤ α/4 := by
    apply (le_div_iff₀ (show 0 < 4*(3+6*K*S) by positivity)).mp at hε
    nlinarith only [hε]
  have hPayB : b*(2*S) ≤ α/4 := by
    have hLe := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*S by positivity)
    have hBudget : b₀*(1+2*S) = α/4 := by dsimp [b₀]; field_simp
    have hPos : 0 ≤ b₀ := by dsimp [b₀]; positivity
    linarith only [hLe,hBudget,hPos]
  change 3*ε+4*(K*(K/(1+K))^r)+2*(3*ε*K+b)*S < α
  nlinarith only [hTail,hPayE,hPayB]


/-- The conditional form of the bad-coupling estimate. A uniform
bound on just the relevant reveal disagreements suffices to make
the probability of a marginal error as small as prescribed. -/
theorem reveal_perturbation_bad_probability {V : Type*} [DecidableEq V]
    {Ω : Type*} [Fintype Ω] (K η β : ℝ) (hK : 0 < K) (hη : 0 < η) (hβ : 0 < β) :
    ∃ r : ℕ, ∃ ε₀ > (0:ℝ), ∃ b₀ > (0:ℝ),
    ∀ (G : SimpleGraph V) (S M : Finset G.edgeSet)
      (activity : G.edgeSet → ℝ) (e : G.edgeSet)
      (q : Ω → ℝ) (R I extra : Ω → Finset G.edgeSet),
      M ∈ matchings (edgeConflict G) S →
      (∀ f, 0 ≤ activity f) →
      IncidentActivityBound G activity S K →
      (∀ f ∈ M, activity f ≤ b₀) →
      e ∈ S → e ∉ M → 0 < activity e →
      (∀ x, 0 ≤ q x) → (∑ x, q x = 1) → (∀ x, extra x ⊆ M) →
      (∀ f ∈ S, (∃ root ∈ e.val, ∃ z ∈ f.val, G.edist root z < ((r+1:ℕ):ℕ∞)) →
        (∑ x, q x*revealMismatch G (R x) (I x) f) ≤ ε₀) →
      (∑ x, if activity e*η <
        |marginal (edgeConflict G) activity (revealedSupport G S M (R x) (extra x)) e-
         marginal (edgeConflict G) activity (revealedSupport G S M (I x) ∅) e|
        then q x else 0) < β := by
  obtain ⟨r,hr,ε₀,hε,b₀,hb,hSmall⟩ :=
    exists_reveal_perturbation_margins K (β*η) hK (mul_pos hβ hη)
  refine ⟨r,ε₀,hε,b₀,hb,?_⟩
  intro G S M activity e q R I extra hM hAct hS hCap he hOut hActE hq hNorm hExtra hErr
  obtain ⟨v,hv⟩ : ∃ v, v ∈ e.val := by
    induction e.val using Sym2.inductionOn with
    | hf u w => exact ⟨u,Sym2.mem_iff.mpr (Or.inl rfl)⟩
  have hBound := expected_marginal_perturbation_of_reveals G S M hM activity hAct K b₀ ε₀
    hK.le hb.le hε.le hS hCap r hr q hq hNorm R I extra hExtra e he hOut v hv hErr
  have hTail := activity_scaled_tail q _ hq (fun x => abs_nonneg _) (activity e) η _
    hActE hη hBound
  exact hTail.trans_lt ((div_lt_iff₀ hη).mpr (hSmall ε₀ b₀ le_rfl le_rfl))

end OverfullWork.Kahn
