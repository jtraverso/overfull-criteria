module

public import OverfullWork.ChenShanNormalizationAfterTransfers
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

private theorem card_sdiff_biUnion_le {V T : Type*} [Fintype T] (A B : T → Finset V) :
    (univ.biUnion A \ univ.biUnion B).card ≤ ∑ t, (A t \ B t).card := by
  refine (card_le_card ?_).trans (card_biUnion_le (s := univ) (t := fun t => A t \ B t))
  intro x hx
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨t,mem_univ _,mem_sdiff.mpr
    ⟨ht,fun hn => hb (mem_biUnion.mpr ⟨t,mem_univ _,hn⟩)⟩⟩

/-- A row containing only originals inherits the original-cell edit
budget, with the same relative coefficient. The growth term is paid
once for each cell in the row. -/
theorem ordinary_row_edit_budget {V J T : Type*} [Fintype J] [Fintype T]
    {old new : Finset V} {a m : ℕ}
    (F₀ : ProductRefinement (J := J) (K := T) old a)
    (F : ProductRefinement (J := J) (K := T) new m) (U : Finset V) (j : J)
    (hGrow : a ≤ m) (hOriginal : Disjoint (F.row j) U) (γ : ℝ)
    (hEdit : ∀ t, ((max (F₀.cells (j,t) \ (F.cells (j,t) \ U)).card
      ((F.cells (j,t) \ U) \ F₀.cells (j,t)).card : ℕ):ℝ) +
      |((F₀.cells (j,t)).card:ℝ)-(F.cells (j,t)).card| ≤ γ*(F.cells (j,t)).card) :
    ((max (F₀.row j \ F.row j).card (F.row j \ F₀.row j).card : ℕ):ℝ) +
      |((F₀.row j).card:ℝ)-(F.row j).card| ≤ γ*(F.row j).card := by
  let left (t : T) := F₀.cells (j,t)
  let right (t : T) := F.cells (j,t)
  let changes (t : T) := max (left t \ right t).card (right t \ left t).card
  have hRight (t : T) : right t \ U = right t :=
    sdiff_eq_self_of_disjoint (hOriginal.mono_left (subset_biUnion_of_mem _ (mem_univ t)))
  have hMax : max (F₀.row j \ F.row j).card (F.row j \ F₀.row j).card ≤ ∑ t, changes t :=
    max_le ((card_sdiff_biUnion_le left right).trans (sum_le_sum fun t _ => le_max_left _ _))
      ((card_sdiff_biUnion_le right left).trans (sum_le_sum fun t _ => le_max_right _ _))
  have hSum : (∑ t : T, ((changes t:ℝ)+((m:ℝ)-a))) ≤ γ*(F.row j).card := by
    have hDiff : |(a:ℝ)-m| = (m:ℝ)-a :=
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hGrow)) |>.trans (by ring)
    have hh (t : T) : (changes t:ℝ)+((m:ℝ)-a) ≤ γ*m := by
      have ht := hEdit t
      change ((max (left t \ (right t \ U)).card ((right t \ U) \ left t).card : ℕ):ℝ) +
        |((F₀.cells (j,t)).card:ℝ)-(F.cells (j,t)).card| ≤ γ*(F.cells (j,t)).card at ht
      rw [hRight,F₀.size,F.size,hDiff] at ht
      exact ht
    calc
      _ ≤ ∑ _ : T, γ*(m:ℝ) := sum_le_sum fun t _ => hh t
      _ = _ := by rw [F.row_card]; simp; ring
  have hAbs : |((F₀.row j).card:ℝ)-(F.row j).card| = (Fintype.card T:ℝ)*((m:ℝ)-a) := by
    rw [F₀.row_card,F.row_card,Nat.cast_mul,Nat.cast_mul]
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hGrow))]
    ring
  rw [hAbs]
  have hh : ((max (F₀.row j \ F.row j).card (F.row j \ F₀.row j).card : ℕ):ℝ) ≤
      ∑ t, (changes t:ℝ) := by exact_mod_cast hMax
  refine (add_le_add hh le_rfl).trans ?_
  simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] using hSum

private theorem outside_union_bound {V Q : Type*} [Fintype Q] (C : Q → Finset V)
  (S : Finset V) (γ : ℝ)
    (hSep : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hC : ∀ i, ((C i \ S).card:ℝ) ≤ γ*(C i).card) :
    ((univ.biUnion C \ S).card:ℝ) ≤ γ*(univ.biUnion C).card := by
  have hSub' : univ.biUnion C \ S ⊆ univ.biUnion (fun q => C q \ S) := by
    intro v hv
    obtain ⟨hvC,hvN⟩ := mem_sdiff.mp hv
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp hvC
    exact mem_biUnion.mpr ⟨q,mem_univ _,mem_sdiff.mpr ⟨hq,hvN⟩⟩
  calc
    _ ≤ ∑ q, ((C q \ S).card:ℝ) := by
      exact_mod_cast (card_le_card hSub').trans card_biUnion_le
    _ ≤ ∑ q, γ*(C q).card := sum_le_sum fun q _ => hC q
    _ = _ := by rw [←mul_sum,card_biUnion (fun _ _ _ _ h => hSep h),Nat.cast_sum]

/-- The fraction outside the original coarse cluster is controlled by
the product-cell arrivals, for both the final cluster and its rows. -/
theorem coarse_and_row_outside_bounds {V K J T : Type*} [Fintype K] [Fintype J] [Fintype T]
    (clean initial final : K → Finset V) (a : K) (m : ℕ)
    (F : ProductRefinement (J := J) (K := T) (final a) m)
    (hSub : clean a ⊆ initial a)
    (hDis : Pairwise (fun b c => Disjoint (final b) (final c))) (γ : ℝ)
    (hAdded : ∀ q, (((F.cells q) ∩ coarseAdded clean final).card:ℝ) ≤ γ*(F.cells q).card) :
    (((final a) \ initial a).card:ℝ) ≤ γ*(final a).card ∧
      ∀ j, (((F.row j) \ initial a).card:ℝ) ≤ γ*(F.row j).card := by
  have hCell (q : J × T) : (((F.cells q) \ initial a).card:ℝ) ≤ γ*(F.cells q).card := by
    refine (show (((F.cells q) \ initial a).card:ℝ) ≤
      (((F.cells q) ∩ coarseAdded clean final).card:ℝ) from by
        exact_mod_cast card_le_card (fun v hv => by
          obtain ⟨hvF,hvN⟩ := mem_sdiff.mp hv
          have hF : v ∈ final a :=
            ((subset_biUnion_of_mem F.cells (mem_univ q)).trans_eq F.cover) hvF
          exact mem_inter.mpr ⟨hvF,(mem_coarseAdded_iff clean final hDis hF).mpr
            (fun hc => hvN (hSub hc))⟩)).trans (hAdded q)
  refine ⟨?_,?_⟩
  · simpa only [F.cover] using outside_union_bound F.cells (initial a) γ F.disjoint hCell
  · intro j
    exact outside_union_bound (fun t : T => F.cells (j,t)) (initial a) γ
      (fun _ _ h => F.disjoint (fun he => h (congrArg Prod.snd he))) (fun t => hCell (j,t))

/-- Ordinary walk pairs may contain vertices moved between visits of
the same coarse cluster. Their original coarse degree test therefore
applies to all surviving vertices, not only to the old row. -/
theorem ordinary_walk_degrees_in_initial_rows {V K J T : Type*}
    [Fintype V] [Fintype J] [Fintype T]
    (G : SimpleGraph V) (clean : K → Finset V) (m : ℕ)
    (F : ∀ a, ProductRefinement (J := J) (K := T) (clean a) m)
    (a b : K) (i j : J) (ρ κ η : ℝ)
    (hPair : IsSuperregularPair (retainedDigraph G) κ ρ (clean a) (clean b))
    (hA : UniformProfileCell (inProfile (retainedDigraph G)) (clean a) ((F a).row i)
      (Fintype.card J) η)
    (hB : UniformProfileCell (outProfile (retainedDigraph G)) (clean b) ((F b).row j)
      (Fintype.card J) η)
    (hη : 0 ≤ η) (hFloor : η ≤ ρ-κ) :
    (∀ x ∈ clean a, |((((F b).row j).filter (G.Adj x)).card:ℝ)-ρ*((F b).row j).card| ≤
      (κ+η)*((F b).row j).card) ∧
    (∀ y ∈ clean b, |((((F a).row i).filter (G.Adj y)).card:ℝ)-ρ*((F a).row i).card| ≤
      (κ+η)*((F a).row i).card) := by
  have hk : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨i⟩
  have hSize (k : K) (t : J) : (clean k).card = Fintype.card J*((F k).row t).card := by
    rw [(F k).parent_card,(F k).row_card,Nat.mul_assoc]
  have hOut (X : Finset V) (x : V) :
      profileCount X (outProfile (retainedDigraph G) x) = (X.filter (G.Adj x)).card := by
    have he : X ∩ outProfile (retainedDigraph G) x = X.filter (G.Adj x) := by
      ext v
      change v ∈ X ∩ univ.filter (G.Adj x) ↔ v ∈ X.filter (G.Adj x)
      simp
    simp [profileCount,he]
  have hIn (X : Finset V) (x : V) :
      profileCount X (inProfile (retainedDigraph G) x) = (X.filter (G.Adj x)).card := by
    have he : X ∩ inProfile (retainedDigraph G) x = X.filter (G.Adj x) := by
      ext v
      change v ∈ X ∩ univ.filter (fun z => G.Adj z x) ↔ v ∈ X.filter (G.Adj x)
      simp [G.adj_comm]
    simp [profileCount,he]
  exact ⟨fun x hx => by
    simpa only [hOut] using refined_degree_bound x (hPair.2.2.1 x hx) hB (hSize b j) hk hη hFloor,
    fun y hy => by
    simpa only [hIn] using refined_degree_bound y (hPair.2.2.2 y hy) hA (hSize a i) hk hη hFloor⟩

/-- Supply the degree and row-edit hypotheses used when sampling
an ordinary step of the actual refined walk. -/
theorem ordinary_walk_step_inputs_after_transfers {V K J T : Type*}
    [Fintype V] [Fintype K] [Fintype T]
    {R : Digraph K} {s : Equiv.Perm K} {L : ℕ}
    {src dst : J → K} {colour : J → Bool}
    (w : RefinedBiUniversalWalk R s L src dst colour)
    (G : SimpleGraph V) (clean final : K → Finset V) (a m : ℕ)
    (F₀ : ∀ k, ProductRefinement (J := Fin (2*L)) (K := T) (clean k) a)
    (F : ∀ k, ProductRefinement (J := Fin (2*L)) (K := T) (final k) m)
    (hDis : Pairwise (fun b c => Disjoint (final b) (final c)))
    (hMarked : ∀ k j, j ≠ w.mark k → (F k).row j ⊆ clean k)
    (hGrow : a ≤ m) (η κ ρ γ ε₀ : ℝ) (hη : 0 ≤ η)
    (hFloor : η ≤ ρ-κ) (hClean : 0 ≤ κ+η) (hError : κ+η+γ ≤ ε₀)
    (hOut : ∀ k j, UniformProfileCell (outProfile (retainedDigraph G)) (clean k)
      ((F₀ k).row j) (2*L) η)
    (hIn : ∀ k j, UniformProfileCell (inProfile (retainedDigraph G)) (clean k)
      ((F₀ k).row j) (2*L) η)
    (hEdit : ∀ k q, ((max ((F₀ k).cells q \ ((F k).cells q \ coarseAdded clean final)).card
      (((F k).cells q \ coarseAdded clean final) \ (F₀ k).cells q).card : ℕ):ℝ) +
      |(((F₀ k).cells q).card:ℝ)-((F k).cells q).card| ≤ γ*((F k).cells q).card)
    (i : Fin w.length) :
    let x := w.visits i
    let y := w.visits (finRotate w.length i)
    let A₀ := (F₀ x.1).row x.2
    let B₀ := (F₀ y.1).row y.2
    let A := (F x.1).row x.2
    let B := (F y.1).row y.2
    y.1 ≠ s x.1 →
    IsSuperregularPair (retainedDigraph G) κ ρ (clean x.1) (clean y.1) →
    ((∀ v ∈ A, |((B₀.filter (G.Adj v)).card:ℝ)-ρ*B₀.card| ≤ (κ+η)*B₀.card) ∧
      (∀ v ∈ B, |((A₀.filter (G.Adj v)).card:ℝ)-ρ*A₀.card| ≤ (κ+η)*A₀.card)) ∧
    ((κ+η)*A₀.card+((max (A₀ \ A).card (A \ A₀).card : ℕ):ℝ) +
      |(A₀.card:ℝ)-A.card| ≤ ε₀*A.card) ∧
    ((κ+η)*B₀.card+((max (B₀ \ B).card (B \ B₀).card : ℕ):ℝ) +
      |(B₀.card:ℝ)-B.card| ≤ ε₀*B.card) := by
  intro x y A₀ B₀ A B hi hPair
  obtain ⟨hA,hB⟩ := refined_walk_rows_of_marked_partition w clean final F hMarked i hi
  obtain ⟨hDA,hDB⟩ := ordinary_walk_degrees_in_initial_rows G clean a F₀ x.1 y.1 x.2 y.2
    ρ κ η hPair (by simpa only [Fintype.card_fin] using hIn x.1 x.2)
    (by simpa only [Fintype.card_fin] using hOut y.1 y.2) hη hFloor
  have hRow (q : K × Fin (2*L)) (hs : (F q.1).row q.2 ⊆ clean q.1) :
      (κ+η)*((F₀ q.1).row q.2).card +
        ((max ((F₀ q.1).row q.2 \ (F q.1).row q.2).card
          ((F q.1).row q.2 \ (F₀ q.1).row q.2).card : ℕ):ℝ) +
        |(((F₀ q.1).row q.2).card:ℝ)-((F q.1).row q.2).card| ≤ ε₀*((F q.1).row q.2).card := by
    have hFinal : (F q.1).row q.2 ⊆ final q.1 :=
      (subset_biUnion_of_mem (F q.1).row (mem_univ q.2)).trans_eq (F q.1).rows_cover
    have hOriginal : Disjoint ((F q.1).row q.2) (coarseAdded clean final) :=
      disjoint_left.mpr (fun v hv hu => ((mem_coarseAdded_iff clean final hDis (hFinal hv)).mp hu) (hs hv))
    have h := ordinary_row_edit_budget (F₀ q.1) (F q.1) (coarseAdded clean final) q.2
      hGrow hOriginal γ (fun t => hEdit q.1 (q.2,t))
    have hSize : (((F₀ q.1).row q.2).card:ℝ) ≤ ((F q.1).row q.2).card := by
      rw [(F₀ q.1).row_card,(F q.1).row_card]
      exact_mod_cast Nat.mul_le_mul_left (Fintype.card T) hGrow
    have hPay := mul_le_mul_of_nonneg_left hSize hClean
    have hTotal := mul_le_mul_of_nonneg_right hError
      (Nat.cast_nonneg (α := ℝ) ((F q.1).row q.2).card)
    linarith only [h,hPay,hTotal]
  exact ⟨⟨fun v hv => hDA v (hA hv),fun v hv => hDB v (hB hv)⟩,hRow x hA,hRow y hB⟩

/-- The ordinary-step degree bounds on the final rows, with each row edit
paid for by the same product-cell budget used for normalization. -/
theorem ordinary_walk_step_final_degrees {V K J T : Type*}
    [Fintype V] [Fintype K] [Fintype T]
    {R : Digraph K} {s : Equiv.Perm K} {L : ℕ}
    {src dst : J → K} {colour : J → Bool}
    (w : RefinedBiUniversalWalk R s L src dst colour)
    (G : SimpleGraph V) (clean final : K → Finset V) (a m : ℕ)
    (F₀ : ∀ k, ProductRefinement (J := Fin (2*L)) (K := T) (clean k) a)
    (F : ∀ k, ProductRefinement (J := Fin (2*L)) (K := T) (final k) m)
    (hDis : Pairwise (fun b c => Disjoint (final b) (final c)))
    (hMarked : ∀ k j, j ≠ w.mark k → (F k).row j ⊆ clean k)
    (hGrow : a ≤ m) (η κ ρ γ ε₀ : ℝ) (hη : 0 ≤ η)
    (hFloor : η ≤ ρ-κ) (hClean : 0 ≤ κ+η) (hError : κ+η+γ ≤ ε₀)
    (hOut : ∀ k j, UniformProfileCell (outProfile (retainedDigraph G)) (clean k)
      ((F₀ k).row j) (2*L) η)
    (hIn : ∀ k j, UniformProfileCell (inProfile (retainedDigraph G)) (clean k)
      ((F₀ k).row j) (2*L) η)
    (hEdit : ∀ k q, ((max ((F₀ k).cells q \ ((F k).cells q \ coarseAdded clean final)).card
      (((F k).cells q \ coarseAdded clean final) \ (F₀ k).cells q).card : ℕ):ℝ) +
      |(((F₀ k).cells q).card:ℝ)-((F k).cells q).card| ≤ γ*((F k).cells q).card)
    (hρ : 0 ≤ ρ) (hρOne : ρ ≤ 1) (i : Fin w.length) :
    let x := w.visits i
    let y := w.visits (finRotate w.length i)
    let A := (F x.1).row x.2
    let B := (F y.1).row y.2
    y.1 ≠ s x.1 →
    IsSuperregularPair (retainedDigraph G) κ ρ (clean x.1) (clean y.1) →

    (∀ v ∈ A, |((B.filter (G.Adj v)).card:ℝ)-ρ*B.card| ≤ ε₀*B.card) ∧
    (∀ v ∈ B, |((A.filter (G.Adj v)).card:ℝ)-ρ*A.card| ≤ ε₀*A.card) := by
  intro x y A B hi hPair
  obtain ⟨⟨hA,hB⟩,hEditA,hEditB⟩ := ordinary_walk_step_inputs_after_transfers
    w G clean final a m F₀ F hDis hMarked hGrow η κ ρ γ ε₀ hη hFloor hClean hError
    hOut hIn hEdit i hi hPair
  have hTransfer (P Q : Finset V) (v : V)
      (hOld : |((P.filter (G.Adj v)).card:ℝ)-ρ*P.card| ≤ (κ+η)*P.card)
      (hBudget : (κ+η)*P.card+((max (P \ Q).card (Q \ P).card : ℕ):ℝ)+
        |(P.card:ℝ)-Q.card| ≤ ε₀*Q.card) :
      |((Q.filter (G.Adj v)).card:ℝ)-ρ*Q.card| ≤ ε₀*Q.card := by
    let S := univ.filter (G.Adj v)
    have hCount (D : Finset V) : profileCount D S = (D.filter (G.Adj v)).card := by
      unfold profileCount
      congr 2
      ext u
      simp [S]
    have h := cleaned_profile_after_walk_adjustment P Q ∅ S hρ hρOne
      (by rwa [hCount]) (le_refl (↑(max (P \ (Q \ ∅)).card ((Q \ ∅) \ P).card) : ℝ))
      (le_refl |(P.card:ℝ)-Q.card|)
    simp only [sdiff_empty,hCount] at h
    exact h.trans hBudget
  exact ⟨fun v hv => hTransfer _ _ v (hA v hv) hEditB,
    fun v hv => hTransfer _ _ v (hB v hv) hEditA⟩

end OverfullWork.ChenShan
