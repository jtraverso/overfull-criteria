module

public import OverfullWork.DirectedArcSelection
public import OverfullWork.KuhnOsthusCycleAbsorberReserveMiddle
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedArcSelection
open scoped Classical

universe u v

/-- The estimates needed when the same reserve is split simultaneously
on several overlapping partitions. The single-vertex estimates are
restricted to every member of the prescribed family. -/
def TracksRestrictedArcStatistics {V I : Type*} [Fintype V]
    (A : I → Finset V) (H G : Digraph V) (p η : ℝ) : Prop :=
  (∀ X Y : Finset V, |(incidences H X Y:ℝ)-p*incidences G X Y| ≤ η*(Fintype.card V:ℝ)^2) ∧
  (∀ x i, |(incidences H {x} (A i):ℝ)-p*incidences G {x} (A i)| ≤ η*Fintype.card V) ∧
  ∀ x i, |(incidences H (A i) {x}:ℝ)-p*incidences G (A i) {x}| ≤ η*Fintype.card V

theorem TracksRestrictedArcStatistics.complement {V I : Type*} [Fintype V]
    {A : I → Finset V} {G H : Digraph V} {p η : ℝ}
    (h : TracksRestrictedArcStatistics A H G p η) (hSub : H ≤ G) :
    TracksRestrictedArcStatistics A (G \ H) G (1-p) η := by
  classical
  refine ⟨fun X Y => ?_,fun x i => ?_,fun x i => ?_⟩
  · rw [complementary_cut_error G H hSub p X Y,abs_neg]
    exact h.1 X Y
  · rw [complementary_cut_error G H hSub p {x} (A i),abs_neg]
    exact h.2.1 x i
  · rw [complementary_cut_error G H hSub p (A i) {x},abs_neg]
    exact h.2.2 x i

/-- Split one digraph at the same rate across all rectangles and all
prescribed local degree rows. The threshold is uniform in the sets and
their overlap. -/
theorem exists_restricted_arc_split (K : ℕ) (hK : 0 < K) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] {I : Type v} [Fintype I] [Nonempty I]
      (A : I → Finset V) (G : Digraph V), Fintype.card I ≤ K → N ≤ Fintype.card V →
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      ∃ H : Digraph V, H ≤ G ∧ TracksRestrictedArcStatistics A H G p η ∧
        TracksRestrictedArcStatistics A (G \ H) G (1-p) η := by
  classical
  let δ := η/(K:ℝ)^2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := BiasedDegreeCutSelection.exists_degree_cut_selection_uniform.{max u v,u} δ hδ
  refine ⟨N,?_⟩
  intro V _ I _ _ A G hIK hn p hp hpOne
  let rows (x : (V × I) × Bool) : V × V → ℝ :=
    if x.2 then weight G {x.1.1} (A x.1.2) else weight G (A x.1.2) {x.1.1}
  let cuts (XY : Finset (V × I) × Finset (V × I)) : V × V → ℝ :=
    weight G (XY.1.image Prod.fst) (XY.2.image Prod.fst)
  have hOrder : Fintype.card V ≤ Fintype.card (V × I) := by
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hOrder' : (Fintype.card V : ℝ) ≤ Fintype.card (V × I) := by exact_mod_cast hOrder
  have hRows (x : (V × I) × Bool) : (∑ e,rows x e^2) ≤ (Fintype.card (V × I):ℝ) := by
    rcases x with ⟨⟨x,i⟩,b⟩
    have hc := card_le_univ (A i)
    cases b
    · simp only [rows,Bool.false_eq_true,ite_false,sum_squared_weight]
      have h : (incidences G (A i) {x}:ℝ) ≤ Fintype.card V := by
        exact_mod_cast (incidences_le G (A i) {x}).trans (by simpa using hc)
      exact h.trans hOrder'
    · simp only [rows,ite_true,sum_squared_weight]
      have h : (incidences G {x} (A i):ℝ) ≤ Fintype.card V := by
        exact_mod_cast (incidences_le G {x} (A i)).trans (by simpa using hc)
      exact h.trans hOrder'
  have hCuts (XY : Finset (V × I) × Finset (V × I)) :
      (∑ e,cuts XY e^2) ≤ 2*(Fintype.card (V × I):ℝ)^2 := by
    exact (cut_variance_bound G _ _).trans (by gcongr)
  obtain ⟨s,hs,hc⟩ := hN p hp hpOne rows cuts (hn.trans hOrder) hRows hCuts
  have hRatio : (Fintype.card (V × I):ℝ) ≤ (K:ℝ)*Fintype.card V := by
    exact_mod_cast (Fintype.card_prod V I).le.trans
      (by rw [Nat.mul_comm K]; exact Nat.mul_le_mul_left _ hIK)
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hLinear : δ*(Fintype.card (V × I):ℝ) ≤ η*Fintype.card V := by
    apply (mul_le_mul_of_nonneg_left hRatio hδ.le).trans
    dsimp only [δ]
    have hk0 : (0:ℝ) < K := by positivity
    have hDiv : η/(K:ℝ)^2*(K:ℝ) = η/(K:ℝ) := by field_simp
    rw [←mul_assoc,hDiv]
    exact mul_le_mul_of_nonneg_right (div_le_self hη.le hK') (Nat.cast_nonneg _)
  have hSquare : δ*(Fintype.card (V × I):ℝ)^2 ≤ η*(Fintype.card V:ℝ)^2 := by
    calc
      _ ≤ δ*((K:ℝ)*Fintype.card V)^2 := by gcongr
      _ = _ := by dsimp only [δ]; field_simp
  let H := selected G s
  have hH : TracksRestrictedArcStatistics A H G p η := by
    refine ⟨fun X Y => ?_,fun x i => ?_,fun x i => ?_⟩
    · let i : I := Classical.arbitrary I
      let addIndex : V ↪ V × I := ⟨fun x => (x,i),fun _ _ h => congrArg Prod.fst h⟩
      have hImage (Z : Finset V) : (Z.map addIndex).image Prod.fst = Z := by
        ext x
        simp only [mem_image,mem_map]
        constructor
        · rintro ⟨z,⟨y,hy,rfl⟩,he⟩
          exact (show y = x from he) ▸ hy
        · intro hx
          exact ⟨(x,i),⟨x,hx,rfl⟩,rfl⟩
      have h := hc (X.map addIndex) (Y.map addIndex)
      change |BiasedDegreeCutSelection.value p (weight G ((X.map addIndex).image Prod.fst)
        ((Y.map addIndex).image Prod.fst)) s| < _ at h
      rw [hImage,hImage,biased_cut_identity] at h
      exact h.le.trans hSquare
    · have h := hs ((x,i),true)
      change |BiasedDegreeCutSelection.value p (weight G {x} (A i)) s| < _ at h
      rw [biased_cut_identity] at h
      exact h.le.trans hLinear
    · have h := hs ((x,i),false)
      change |BiasedDegreeCutSelection.value p (weight G (A i) {x}) s| < _ at h
      rw [biased_cut_identity] at h
      exact h.le.trans hLinear
  exact ⟨H,selected_le G s,hH,hH.complement (selected_le G s)⟩

open DirectedRegularPairs in
/-- Turn the common rectangle and local degree estimates into
superregularity on any prescribed pair of sufficiently large cells. -/
theorem TracksRestrictedArcStatistics.superregular {V I : Type*} [Fintype V]
    {A : I → Finset V} {G H : Digraph V} {p η ε δ β d : ℝ}
    (h : TracksRestrictedArcStatistics A H G p η) (hp : 0 ≤ p) (hpOne : p ≤ 1)
    (hε : 0 ≤ ε) (hSmall : ε ≤ δ/4) (hδ : 0 < δ) (hδOne : δ ≤ 1) (hβ : 0 < β)
    (hOrder : 0 < Fintype.card V) (hCut : η ≤ (δ/4)*(β*δ)^2)
    (hLocal : η ≤ (δ/4)*β) (i j : I)
    (hi : β*Fintype.card V ≤ ((A i).card:ℝ)) (hj : β*Fintype.card V ≤ ((A j).card:ℝ))
    (hPair : IsSuperregularPair G ε d (A i) (A j)) :
    IsSuperregularPair H δ (p*d) (A i) (A j) := by
  classical
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast hOrder
  have hScale (S T : Finset V) (hS : (β*δ)*Fintype.card V ≤ (S.card:ℝ))
      (hT : (β*δ)*Fintype.card V ≤ (T.card:ℝ)) :
      |density H S T-p*density G S T| ≤ δ/4 := by
    have hBase : 0 < (β*δ)*Fintype.card V := by positivity
    have hArea : 0 < (S.card:ℝ)*(T.card:ℝ) :=
      mul_pos (hBase.trans_le hS) (hBase.trans_le hT)
    have hAreaLower := mul_le_mul hS hT hBase.le (Nat.cast_nonneg S.card)
    have hBudget := mul_le_mul_of_nonneg_right hCut (sq_nonneg (Fintype.card V:ℝ))
    have hSpend := mul_le_mul_of_nonneg_left hAreaLower (show 0 ≤ δ/4 by positivity)
    unfold density
    rw [←mul_div_assoc,←sub_div,abs_div,abs_of_pos hArea]
    exact (div_le_iff₀ hArea).mpr (by nlinarith only [h.1 S T,hBudget,hSpend])
  have hFullBound :
      (β*δ)*Fintype.card V ≤ ((A i).card:ℝ) ∧
        (β*δ)*Fintype.card V ≤ ((A j).card:ℝ) := by
    have hh : (β*δ)*Fintype.card V ≤ β*Fintype.card V := by
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hβ.le hδOne) hN.le
    exact ⟨hh.trans hi, hh.trans hj⟩
  have hFull := hScale (A i) (A j) hFullBound.1 hFullBound.2
  have hError {x y c b : ℝ} (hb : 0 ≤ b) (hTrack : |x-p*y| ≤ (δ/4)*b)
      (hOld : |y-c| ≤ ε*b) : |x-p*c| ≤ (δ/2)*b := by
    have hScaled : |p*(y-c)| ≤ ε*b := by
      rw [abs_mul,abs_of_nonneg hp]
      exact (mul_le_mul_of_nonneg_left hOld hp).trans
        (mul_le_of_le_one_left (mul_nonneg hε hb) hpOne)
    have hTri := abs_add_le (x-p*y) (p*(y-c))
    rw [show (x-p*y)+p*(y-c) = x-p*c by ring] at hTri
    have hTo := mul_le_mul_of_nonneg_right hSmall hb
    linarith only [hTri,hTrack,hScaled,hTo]
  refine ⟨?_,?_,?_,?_⟩
  · intro S hS T hT hs ht
    have hWidth : ε ≤ δ := by linarith only [hSmall,hδ]
    have hOld := hPair.1 S hS T hT
      ((mul_le_mul_of_nonneg_left hWidth (Nat.cast_nonneg _)).trans hs)
      ((mul_le_mul_of_nonneg_left hWidth (Nat.cast_nonneg _)).trans ht)
    have hRect := hScale S T
      ((by nlinarith only [mul_le_mul_of_nonneg_right hi hδ.le] :
        (β*δ)*Fintype.card V ≤ ((A i).card:ℝ)*δ).trans hs)
      ((by nlinarith only [mul_le_mul_of_nonneg_right hj hδ.le] :
        (β*δ)*Fintype.card V ≤ ((A j).card:ℝ)*δ).trans ht)
    have hCentre := hError (show (0:ℝ) ≤ 1 by norm_num) (by simpa using hRect)
      (by simpa using hOld.le)
    have hTri := abs_sub_le (density H S T) (p*density G (A i) (A j)) (density H (A i) (A j))
    rw [abs_sub_comm (p*density G (A i) (A j))] at hTri
    linarith only [hCentre,hFull,hTri,hδ]
  · have he := hError (show (0:ℝ) ≤ 1 by norm_num) (by simpa using hFull)
      (by simpa using hPair.2.1)
    linarith only [he,hδ]
  · intro x hx
    have hIdentity (L : Digraph V) :
        profileCount (A j) (outProfile L x) = (incidences L {x} (A j):ℝ) := by
      simp only [profileCount,outProfile,inter_filter,inter_univ,card_filter,Nat.cast_sum,
        incidences_eq_sum,sum_singleton,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    have hTrack := (h.2.1 x j).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hLocal hN.le,
        mul_le_mul_of_nonneg_left hj (show 0 ≤ δ/4 by positivity)] :
      η*Fintype.card V ≤ (δ/4)*((A j).card:ℝ))
    simp only [← hIdentity] at hTrack
    simpa only [mul_assoc] using (hError (Nat.cast_nonneg _) hTrack (hPair.2.2.1 x hx)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hδ] : δ/2 ≤ δ) (Nat.cast_nonneg _))
  · intro y hy
    have hIdentity (L : Digraph V) :
        profileCount (A i) (inProfile L y) = (incidences L (A i) {y}:ℝ) := by
      simp only [incidences,sum_singleton,inNeighbours,profileCount,inProfile,inter_filter,inter_univ]
    have hTrack := (h.2.2 y i).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hLocal hN.le,
        mul_le_mul_of_nonneg_left hi (show 0 ≤ δ/4 by positivity)] :
      η*Fintype.card V ≤ (δ/4)*((A i).card:ℝ))
    simp only [← hIdentity] at hTrack
    simpa only [mul_assoc] using (hError (Nat.cast_nonneg _) hTrack (hPair.2.2.2 y hy)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hδ] : δ/2 ≤ δ) (Nat.cast_nonneg _))

/-- The two disjoint halves preserve the same prescribed family of
superregular pairs, with half the density floor in each pair. -/
theorem exists_half_split_of_superregular_pairs (K : ℕ) (hK : 0 < K)
    (β δ : ℝ) (hβ : 0 < β)
    (hδ : 0 < δ) (hδOne : δ ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] {I : Type v} [Fintype I] [Nonempty I]
      (A : I → Finset V) (G : Digraph V), Fintype.card I ≤ K → N ≤ Fintype.card V →
      (∀ i, β*Fintype.card V ≤ ((A i).card:ℝ)) →
      ∃ H : Digraph V, H ≤ G ∧ H ⊔ (G \ H) = G ∧ Disjoint H (G \ H) ∧
        ∀ i j ε d, 0 ≤ ε → ε ≤ δ/4 → IsLowerSuperregularPair G ε d (A i) (A j) →
          IsLowerSuperregularPair H δ (d/2) (A i) (A j) ∧
          IsLowerSuperregularPair (G \ H) δ (d/2) (A i) (A j) := by
  classical
  let η := min ((δ/4)*(β*δ)^2) ((δ/4)*β)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨N,hN⟩ := exists_restricted_arc_split.{u,v} K hK η hη
  refine ⟨max N 1,?_⟩
  intro V _ I _ _ A G hI hn hSize
  have hOrder : 0 < Fintype.card V := (le_max_right N 1).trans hn
  obtain ⟨H,hLe,hTrack,hRest⟩ := hN A G hI ((le_max_left N 1).trans hn)
    (1/2) (by norm_num) (by norm_num)
  have hRest' : TracksRestrictedArcStatistics A (G \ H) G (1/2) η := by
    convert hRest using 1
    norm_num
  obtain ⟨hCover,hDis⟩ := exact_partition G H hLe
  refine ⟨H,hLe,hCover,hDis,?_⟩
  rintro i j ε d hε hSmall ⟨d',hd,hdOne,hPair⟩
  have hKeep {D : Digraph V} (hD : TracksRestrictedArcStatistics A D G (1/2) η) :
      IsLowerSuperregularPair D δ (d/2) (A i) (A j) := by
    have hNew := hD.superregular (by norm_num) (by norm_num) hε hSmall hδ hδOne hβ hOrder
      (min_le_left _ _) (min_le_right _ _) i j (hSize i) (hSize j) hPair
    refine ⟨d'/2, by linarith only [hd], by linarith only [hdOne], ?_⟩
    simpa only [one_div,one_mul,mul_comm d',div_eq_mul_inv] using hNew
  exact ⟨hKeep hTrack,hKeep hRest'⟩

/-- Removing an external remainder affects only its intersection with
the reserved half. This is the deletion used in Claim 3 of Granet's
proof of Lemma 6.24. -/
theorem superregular_after_external_arc_deletion {V : Type*} [Fintype V]
    {D H : Digraph V} (k : ℕ) (hLoss : ∀ v, inDegree H v ≤ k ∧ outDegree H v ≤ k)
    (U W : Finset V) (hU : U.Nonempty) (hW : W.Nonempty) (m : ℕ)
    (hCardU : U.card = m) (hCardW : W.card = m)
    (ε η d a : ℝ) (hη : 0 < η) (hηOne : η ≤ 1)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hTol : 2*(ε+a) ≤ η)
    (hBudget : (k:ℝ) ≤ a*((m:ℝ)*η)) (hPair : IsLowerSuperregularPair D ε d U W) :
    IsLowerSuperregularPair (D \ H) η d U W := by
  have hSub : D ⊓ H ≤ D := inf_le_left
  have hMono {A B : Digraph V} (hAB : A ≤ B) (v : V) :
      inDegree A v ≤ inDegree B v ∧ outDegree A v ≤ outDegree B v := by
    constructor <;> apply card_le_card <;> intro x hx <;>
      exact mem_filter.mpr ⟨mem_univ _, hAB (mem_filter.mp hx).2⟩
  have hCost (v : V) : inDegree (D ⊓ H) v ≤ k ∧ outDegree (D ⊓ H) v ≤ k := by
    obtain ⟨hi,ho⟩ := hMono (show D ⊓ H ≤ H from inf_le_right) v
    exact ⟨hi.trans (hLoss v).1,ho.trans (hLoss v).2⟩
  have hDelete : D \ (D ⊓ H) = D \ H := by
    ext x y
    simp only [Digraph.sdiff_adj]
    change (D.Adj x y ∧ ¬(D.Adj x y ∧ H.Adj x y)) ↔ D.Adj x y ∧ ¬H.Adj x y
    tauto
  rw [←hDelete]
  exact IsLowerSuperregularPair.after_bounded_arc_deletion hSub k hCost U W hU hW m
    hCardU hCardW ε η d a hη hηOne ha hd hTol hBudget hPair

end OverfullWork.ChenShan
