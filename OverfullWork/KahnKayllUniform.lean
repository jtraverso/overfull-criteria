module

public import OverfullWork.KahnKayllExchange
public import OverfullWork.KahnKayllGap
public import OverfullWork.KahnKayllSlack

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

universe u

/-- The simple-host uniform-marginal case of the Kahn–Kayll avoidance
bound, at the large-degree scale needed by list coloring. The proof
uses the first two exchanges in Lemma 8.1. Small individual edge
marginals bound the internal contribution inside the small set. -/
theorem jointVacancy_lower_of_small_marginals (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ q > 0, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (a : G.edgeSet → ℝ)
      (_ha : ∀ e, 0 ≤ a e) (S : Finset G.edgeSet) (t : ℝ),
      0 < t → (4*(⌈2/δ⌉₊ : ℝ))/δ ≤ t →
      (∀ v, δ ≤ vacancy G a S v) →
      (∀ e ∈ S, marginal (edgeConflict G) a S e ≤ 1/t) →
      ∀ x y, x ≠ y → q ≤ jointVacancy G a S x y := by
  let N := ⌈2/δ⌉₊
  let s₀ := min (δ/8) (δ^2/4)
  have hs₀ : 0 < s₀ := lt_min (by positivity) (by positivity)
  have hs₈ : s₀ ≤ δ/8 := min_le_left ..
  have hs₁ : s₀ < 1 := by linarith
  have hs₂ : s₀ ≤ δ^2/2 :=
    (show s₀ ≤ δ^2/4 from min_le_right ..).trans (by nlinarith only [sq_nonneg δ])
  let q := (s₀^(3^(N^2)))^3
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨q,hq,?_⟩
  intro V _ _ G a ha S t ht htN hVac hMarg x y hxy
  obtain ⟨b,hb₀,hbs,hGap⟩ := exists_joint_vacancy_gap G a ha S δ s₀ hδ hs₀ hs₁ hs₂ hVac x
  let J := jointVacancy G a S
  let Z := insert x (univ.filter fun z => J x z < δ^2/2)
  let W := insert x (Z.filter fun z => J x z < b^3)
  have hb : 0 < b := (pow_pos hs₀ _).trans_le hb₀
  have hb₁ : b ≤ 1 := hbs.trans hs₁.le
  have hb₈ : b ≤ δ/8 := hbs.trans hs₈
  have hbCube : b^3 ≤ b := by simpa only [pow_one] using pow_le_pow_of_le_one hb.le hb₁ (by decide : 1 ≤ 3)
  have hLessCut : b^3 ≤ δ^2/2 := hbCube.trans (hbs.trans hs₂)
  have hAtZ (z : V) (hz : J x z < b^3) : z ∈ Z :=
    mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hz.trans_le hLessCut⟩)
  have hxZ : x ∈ Z := mem_insert_self _ _
  have hWZ : W ⊆ Z := by
    intro w hw
    exact (mem_insert.mp hw).elim (fun h => h.symm ▸ hxZ) (fun h => (mem_filter.mp h).1)
  by_contra! hBad
  have hxyB : J x y < b^3 := hBad.trans_le (pow_le_pow_left₀ (by positivity) hb₀ _)
  have hyW : y ∈ W := mem_insert_of_mem (mem_filter.mpr ⟨hAtZ y hxyB,hxyB⟩)
  have hxW : x ∈ W := mem_insert_self _ _
  have hSmallTriangle (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hav : J u v < b^3) (haw : J u w < b^3) : J v w < b := by
    have hPos : 0 ≤ J v w := by
      change 0 ≤ jointVacancy G a S v w
      rw [jointVacancy_eq_product G a ha]
      exact mul_nonneg (vacancy_pos G a ha S v).le (vacancy_pos G a ha _ w).le
    have h := jointVacancy_triangle_exchange G a ha S u v w huv huw hvw
    change vacancy G a S u * J v w ≤ J u v + J u w at h
    have h₁ := (mul_le_mul_of_nonneg_right (hVac u) hPos).trans h
    have h₂ : 2*b^3 ≤ δ*b := by
      have hSquare : b^2 ≤ b := by simpa only [pow_one] using pow_le_pow_of_le_one hb.le hb₁ (by decide : 1 ≤ 2)
      nlinarith only [mul_le_mul_of_nonneg_right hSquare hb.le,
        mul_le_mul_of_nonneg_right hb₈ hb.le, sq_nonneg b]
    exact lt_of_mul_lt_mul_left (h₁.trans_lt (by linarith only [hav,haw,h₂])) hδ.le
  have hOutFloor (w : V) (hw : w ∉ W) : b ≤ J y w := by
    have hwy : w ≠ y := fun he => hw (he.symm ▸ hyW)
    have hwx : w ≠ x := fun he => hw (he.symm ▸ hxW)
    by_contra! h
    have hyw : J y w < b^3 := (hGap y (hWZ hyW) w).resolve_right (not_le_of_gt h)
    have hyx : J y x < b^3 := by
      change jointVacancy G a S y x < b^3
      rw [jointVacancy_comm]
      exact hxyB
    have hxw₁ := hSmallTriangle y x w (Ne.symm hxy) (Ne.symm hwy) (Ne.symm hwx) hyx hyw
    have hxw := (hGap x hxZ w).resolve_right (not_le_of_gt hxw₁)
    exact hw (mem_insert_of_mem (mem_filter.mpr ⟨hAtZ w hxw,hxw⟩))
  let I := (incidentEdges G S y).filter fun e => oppositeEndpoint G e y ∈ W
  let O := (incidentEdges G S y).filter fun e => oppositeEndpoint G e y ∉ W
  let out := eventMass (matchingPointMass G a S)
    (fun M => freeIn G M.val x ∧ ∃ e ∈ O, e ∈ M.val)
  have hO (e : G.edgeSet) (he : e ∈ O) : y ∈ e.val ∧ x ∉ e.val := by
    have hy' : y ∈ e.val := (mem_filter.mp (mem_filter.mp he).1).2
    refine ⟨hy',?_⟩
    intro hx'
    have hEnds : x = y ∨ x = Sym2.Mem.other hy' := by
      nth_rw 1 [← Sym2.other_spec hy'] at hx'
      exact Sym2.mem_iff.mp hx'
    have hOther := hEnds.resolve_left hxy
    exact (mem_filter.mp he).2 (by simpa only [oppositeEndpoint,dite_eq_left hy',← hOther] using hxW)
  have hOut : out < b^2 := by
    have h := jointVacancy_ge_outgoing_mass G a ha S O x y b hO
      (fun e he => hOutFloor _ (mem_filter.mp he).2)
    have h' : b*out < b*b^2 := h.trans_lt (by simpa only [pow_succ',pow_two,mul_assoc] using hxyB)
    exact lt_of_mul_lt_mul_left h' hb.le
  have hCount : W.card ≤ N := by
    have hC : (Z.card : ℝ) ≤ (N : ℝ) :=
      (card_small_joint_vacancy G a ha S δ hδ hVac x).le.trans (Nat.le_ceil _)
    exact (card_le_card hWZ).trans (by exact_mod_cast hC)
  have hInside : (∑ e ∈ I, marginal (edgeConflict G) a S e) ≤ δ/4 := by
    have hIt : ((I.card : ℝ)) ≤ (N : ℝ) :=
      Nat.cast_le.mpr ((internal_incident_card_le G S y W).trans hCount)
    calc
      _ ≤ ∑ _e ∈ I, 1/t := sum_le_sum fun e he => hMarg e (mem_filter.mp (mem_filter.mp he).1).1
      _ = (I.card : ℝ)/t := by simp [div_eq_mul_inv]
      _ ≤ (N : ℝ)/t := div_le_div_of_nonneg_right hIt ht.le
      _ ≤ δ/4 := by
        apply (div_le_iff₀ ht).mpr
        have h := (div_le_iff₀ hδ).mp htN
        linarith only [h]
  have hBound := vacancy_le_joint_add_inside_add_outside G a ha S W x y
  change vacancy G a S x ≤ J x y + (∑ e ∈ I, marginal (edgeConflict G) a S e) + out at hBound
  have hbSquare : b^2 ≤ b := by simpa only [pow_one] using pow_le_pow_of_le_one hb.le hb₁ (by decide : 1 ≤ 2)
  have hJ := hxyB.trans_le hbCube
  have hO' := hOut.trans_le hbSquare
  have hSum : J x y + (∑ e ∈ I, marginal (edgeConflict G) a S e) + out < δ := by
    linarith only [hJ,hO',hInside,hb₈,hδ]
  exact (not_lt_of_ge (hVac x)) (hBound.trans_lt hSum)

/-- The initial endpoint avoidance estimate needed for asymptotic
list coloring on simple graphs. Both constants are fixed before the host. -/
theorem uniform_simple_avoidance_for_large_t (η : ℝ) (hη : 0 < η) :
    ∃ q > 0, ∃ t₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (U : Finset G.edgeSet) (activity : G.edgeSet → ℝ) (t : ℕ),
        t₀ ≤ t → (1+η)*((G.maxDegree:ℝ)+1) ≤ (t:ℝ) →
        (∀ e, 0 < activity e) →
        (∀ e ∈ U, marginal (edgeConflict G) activity U e = 1/(t:ℝ)) →
        ∀ e ∈ U, q ≤ partition (edgeConflict G) activity (residual (edgeConflict G) U {e}) /
          partition (edgeConflict G) activity U := by
  let δ := 1-(1+η/2)⁻¹
  have hδ : 0 < δ := by
    dsimp [δ]
    rw [← one_div]
    exact sub_pos.mpr ((div_lt_one (by positivity : 0 < 1+η/2)).mpr (by linarith))
  have hδ₁ : δ ≤ 1 := sub_le_self _ (by positivity)
  obtain ⟨q,hq,hBound⟩ := jointVacancy_lower_of_small_marginals.{u} δ hδ hδ₁
  let t₀ := ⌈(4*(⌈2/δ⌉₊ : ℝ))/δ⌉₊
  refine ⟨q,hq,t₀,?_⟩
  intro V _ _ G _ U a t ht₀ hηt ha hMarg e _
  have ht : 0 < (t : ℝ) := (show 0 < (1+η)*((G.maxDegree:ℝ)+1) by positivity).trans_le hηt
  obtain ⟨_,hVac,_⟩ := uniform_small_joint_vacancy_set G U a (fun f => (ha f).le) (t:ℝ) η hη hηt hMarg
  let x := e.val.out.1
  have hx : x ∈ e.val := Sym2.out_fst_mem _
  let y := Sym2.Mem.other hx
  have hxy : x ≠ y := by
    have hh := adj_oppositeEndpoint G e x hx
    rw [oppositeEndpoint,dite_eq_left hx] at hh
    exact hh.ne
  rw [← jointVacancy_on_edge_eq_residual G a U e x hx]
  exact hBound V G a (fun f => (ha f).le) U (t:ℝ) ht
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht₀)) hVac (fun f hf => (hMarg f hf).le) x y hxy

end OverfullWork.Kahn
