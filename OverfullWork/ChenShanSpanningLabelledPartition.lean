module

public import OverfullWork.ChenShanLabelledCoarseChanges
public import OverfullWork.ChenShanRefinedBiUniversalWalk
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- Retain every surviving original in its old visit initially, and put
all coarse arrivals in the marked visit. Only originals are redistributed
when balancing the visits. -/
theorem exists_marked_refinement_of_adjusted_cluster {V J : Type*} [Fintype J]
    (O : J → Finset V) (P : Finset V) (mark : J) (m u : ℕ)
    (hDis : Pairwise (fun i j => Disjoint (O i) (O j)))
    (hOld : ∀ j, (O j).card = m)
    (hSize : P.card = Fintype.card J*(m+u))
    (hArr : (P \ univ.biUnion O).card ≤ m+u) :
    ∃ C : J → Finset V,
      (∀ j, (C j).card = m+u) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      univ.biUnion C = P ∧ C mark \ univ.biUnion O = P \ univ.biUnion O ∧
      (∀ j ≠ mark, C j ⊆ univ.biUnion O) ∧
      ∀ j, (O j \ C j).card ≤ (O j \ P).card +
        if j = mark then (P \ univ.biUnion O).card else 0 := by
  let clean := univ.biUnion O
  let A := P \ clean
  let B (j : J) := (O j ∩ P) ∪ if j = mark then A else ∅
  have hClean (j : J) : O j ⊆ clean := subset_biUnion_of_mem O (mem_univ j)
  have hCross (j : J) : Disjoint (O j ∩ P) A := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hy).2 (hClean j (mem_inter.mp hx).1)
  have hBdis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    have hLocal : Disjoint (O i ∩ P) (O j ∩ P) :=
      (hDis hij).mono inter_subset_left inter_subset_left
    by_cases hi : i = mark
    · subst i
      simp only [B,ite_true,ite_eq_right (Ne.symm hij),union_empty,disjoint_union_left]
      exact ⟨hLocal,(hCross j).symm⟩
    by_cases hj : j = mark
    · subst j
      simp only [B,ite_true,ite_eq_right hij,union_empty,disjoint_union_right]
      exact ⟨hLocal,hCross i⟩
    · simpa only [B,ite_eq_right hi,ite_eq_right hj,union_empty] using hLocal
  have hBcov : univ.biUnion B = P := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      have hSub : B j ⊆ P := by
        by_cases he : j = mark <;> simp only [B,he,ite_true,ite_false,union_empty]
        · exact union_subset inter_subset_right sdiff_subset
        · exact inter_subset_right
      exact hSub hj
    · intro hx
      by_cases hc : x ∈ clean
      · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hc
        exact mem_biUnion.mpr ⟨j,mem_univ _,mem_union_left _ (mem_inter.mpr ⟨hj,hx⟩)⟩
      · exact mem_biUnion.mpr ⟨mark,mem_univ _,by
          simpa only [B,ite_true] using mem_union_right (O mark ∩ P) (mem_sdiff.mpr ⟨hx,hc⟩ : x ∈ A)⟩
  have hTotal : (∑ j, (B j).card) = Fintype.card J*(m+u) := by
    rw [← card_biUnion (fun _ _ _ _ h => hBdis h),hBcov,hSize]
  have hInside (j : J) (hj : j ≠ mark) : B j ⊆ clean := by
    simp only [B,ite_eq_right hj,union_empty]
    exact inter_subset_left.trans (hClean j)
  have hSmall (j : J) (hj : j ≠ mark) : (B j).card ≤ m+u := by
    simp only [B,ite_eq_right hj,union_empty]
    exact (card_le_card inter_subset_left).trans (by rw [hOld]; omega)
  have hMark : B mark \ clean = A := by
    ext x
    simp only [B,ite_true,mem_sdiff,mem_union,mem_inter]
    simp only [A,mem_sdiff]
    tauto
  obtain ⟨C,hC,hCdis,hCov,hKeep,_,_,hRest,hLoss⟩ :=
    exists_equalized_visits_preserving_coarse_arrivals B hBdis clean mark (m+u)
      hInside (by rwa [hMark]) hTotal hSmall
  refine ⟨C,hC,hCdis,hCov.trans hBcov,hKeep.trans hMark,fun j hj => (hRest j hj).2.1,?_⟩
  intro j
  have hOldLoss : O j \ B j ⊆ O j \ P := by
    intro x hx
    obtain ⟨hxo,hxb⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hxo,fun hp => hxb (mem_union_left _ (mem_inter.mpr ⟨hxo,hp⟩))⟩
  have hMarkCard : (B mark).card ≤ m+A.card := by
    simp only [B,ite_true]
    refine (card_union_le _ _).trans ?_
    have hh := card_le_card (inter_subset_left : O mark ∩ P ⊆ O mark)
    rw [hOld mark] at hh
    omega
  refine (hLoss O j).trans (Nat.add_le_add (card_le_card hOldLoss) ?_)
  change (B mark).card ≤ m+(P \ univ.biUnion O).card at hMarkCard
  split_ifs <;> omega

/-- Refine each adjusted coarse cluster inside each immutable label.
The resulting product cells cover all vertices and inherit the marked
placement rule and the per-cell loss bound. -/
theorem exists_spanning_labelled_product_refinement {V K L J T : Type*}
    [Fintype V] [Fintype K] [Fintype L] [Fintype J] [Fintype T]
    (labels : L → Finset V)
    (hLabels : Pairwise (fun l l' => Disjoint (labels l) (labels l')))
    (O : L → K × (J × T) → Finset V) (P : L → K × T → Finset V)
    (mark : K → J) (m u : L → ℕ)
    (hOldDis : ∀ l, Pairwise (fun i j => Disjoint (O l i) (O l j)))
    (hOldSize : ∀ l i, (O l i).card = m l)
    (hLabel : ∀ l a, P l a ⊆ labels l)
    (hDis : ∀ l, Pairwise (fun i j => Disjoint (P l i) (P l j)))
    (hSize : ∀ l a, (P l a).card = Fintype.card J*(m l+u l))
    {support : Finset V}
    (hSpan : univ.biUnion (labelledCell P) = support)
    (hArr : ∀ l a t, (P l (a,t) \ univ.biUnion (fun j => O l (a,(j,t)))).card ≤ m l+u l) :
    let clean (a : K) := univ.biUnion (fun q : J × T => labelledCell O (a,q))
    let final (a : K) := univ.biUnion (fun t => labelledCell P (a,t))
    ∃ C : L → K × (J × T) → Finset V,
      (∀ l a t, univ.biUnion (fun j => C l (a,(j,t))) = P l (a,t)) ∧
      (∀ l i, C l i ⊆ labels l) ∧
      (∀ l a j t, j ≠ mark a → C l (a,(j,t)) ⊆ clean a) ∧
      (∀ l a j t, (O l (a,(j,t)) \ C l (a,(j,t))).card ≤ (O l (a,(j,t)) \ P l (a,t)).card +
        if j = mark a then (P l (a,t) \ univ.biUnion (fun j' => O l (a,(j',t)))).card else 0) ∧
      Pairwise (fun a b => Disjoint (final a) (final b)) ∧ univ.biUnion final = support ∧
      ∃ F : ∀ a, ProductRefinement (J := J) (K := T) (final a) (∑ l, (m l+u l)),
        (∀ a q, (F a).cells q = labelledCell C (a,q)) ∧
        ∀ a j, j ≠ mark a → (F a).row j ⊆ clean a := by
  intro clean final
  have hLocal (l : L) (a : K) (t : T) :=
    exists_marked_refinement_of_adjusted_cluster (fun j => O l (a,(j,t))) (P l (a,t))
      (mark a) (m l) (u l)
      (fun j k hjk => hOldDis l (fun h => hjk (congrArg (fun i : K × (J × T) => i.2.1) h)))
      (fun _ => hOldSize l _) (hSize l _) (hArr l a t)
  choose D hD hDdis hDcov hDkeep hDinside hDloss using hLocal
  let C (l : L) (q : K × (J × T)) := D l q.1 q.2.2 q.2.1
  have hSub (l : L) (a : K) (j : J) (t : T) : C l (a,(j,t)) ⊆ P l (a,t) := by
    rw [← hDcov l a t]
    exact subset_biUnion_of_mem _ (mem_univ j)
  have hCLabel (l : L) (q : K × (J × T)) : C l q ⊆ labels l :=
    (hSub l q.1 q.2.1 q.2.2).trans (hLabel l (q.1,q.2.2))
  have hCDis (l : L) : Pairwise (fun i j => Disjoint (C l i) (C l j)) := by
    rintro ⟨a,j,t⟩ ⟨b,k,v⟩ hn
    by_cases hab : (a,t) = (b,v)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hab
      exact hDdis l a t (fun h => hn (by change j = k at h; rw [h]))
    · exact (hDis l hab).mono (hSub l a j t) (hSub l b k v)
  have hCover (a : K) : univ.biUnion (fun q : J × T => labelledCell C (a,q)) = final a := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨j,t⟩,_,hq⟩ := mem_biUnion.mp hx
      obtain ⟨l,_,hl⟩ := mem_biUnion.mp hq
      exact mem_biUnion.mpr ⟨t,mem_univ _, mem_biUnion.mpr ⟨l,mem_univ _,hSub l a j t hl⟩⟩
    · intro hx
      obtain ⟨t,_,ht⟩ := mem_biUnion.mp hx
      obtain ⟨l,_,hl⟩ := mem_biUnion.mp ht
      rw [← hDcov l a t] at hl
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hl
      exact mem_biUnion.mpr ⟨(j,t),mem_univ _,mem_biUnion.mpr ⟨l,mem_univ _,hj⟩⟩
  have hPDis := labelledCell_pairwise_disjoint labels hLabels P hLabel hDis
  have hFinalDis : Pairwise (fun a b => Disjoint (final a) (final b)) := by
    intro a b hab
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hx
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (hPDis (fun h => hab (congrArg Prod.fst h))) ht hv
  have hFinalCov : univ.biUnion final = support := by
    rw [← hSpan]
    ext x
    constructor
    · intro hx
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
      obtain ⟨t,_,ht⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨(a,t),mem_univ _,ht⟩
    · intro hx
      obtain ⟨⟨a,t⟩,_,ht⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨a,mem_univ _,mem_biUnion.mpr ⟨t,mem_univ _,ht⟩⟩
  have hInside (l : L) (a : K) (j : J) (t : T) (hj : j ≠ mark a) : C l (a,(j,t)) ⊆ clean a := by
    intro x hx
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp (hDinside l a t j hj hx)
    exact mem_biUnion.mpr ⟨(k,t),mem_univ _,mem_biUnion.mpr ⟨l,mem_univ _,hk⟩⟩
  let F := labelledProductRefinement labels hLabels C hCLabel hCDis final (fun l => m l+u l)
    (fun l q => hD l q.1 q.2.2 q.2.1) hCover
  refine ⟨C,hDcov,hCLabel,hInside,fun l a j t => hDloss l a t j,hFinalDis,hFinalCov,F,fun _ _ => rfl,?_⟩
  intro a j hj x hx
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp hx
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp ht
  exact hInside l a j t hj hl

/-- Arrivals consist of the net growth and one replacement for each
original that left. This turns a coarse transfer-loss bound into the
capacity test needed for the marked visit. -/
theorem coarse_arrival_card_of_growth {V J : Type*} [Fintype J]
    (O : J → Finset V) (P : Finset V) (m u : ℕ)
    (hDis : Pairwise (fun i j => Disjoint (O i) (O j)))
    (hOld : ∀ j, (O j).card = m) (hSize : P.card = Fintype.card J*(m+u)) :
    let clean := univ.biUnion O
    (P \ clean).card = Fintype.card J*u + (clean \ P).card := by
  intro clean
  have hClean : clean.card = Fintype.card J*m := by
    change (univ.biUnion O).card = _
    rw [card_biUnion (fun _ _ _ _ h => hDis h)]
    simp [hOld]
  have hA := card_sdiff_add_card_inter P clean
  have hB := card_sdiff_add_card_inter clean P
  rw [inter_comm clean P,hClean] at hB
  rw [hSize,Nat.mul_add] at hA
  omega

/-- Apply the marked-row rule to the refined walk. Both rows of any
step outside the Hamilton cycle are contained in the cleaned clusters. -/
theorem refined_walk_rows_of_marked_partition {V K J T : Type*} [Fintype T]
    {R : Digraph K} {s : Equiv.Perm K} {L : ℕ}
    {src dst : J → K} {colour : J → Bool}
    (W : RefinedBiUniversalWalk R s L src dst colour)
    (clean final : K → Finset V) {m : ℕ}
    (F : ∀ a, ProductRefinement (J := Fin (2*L)) (K := T) (final a) m)
    (hRows : ∀ a j, j ≠ W.mark a → (F a).row j ⊆ clean a)
    (i : Fin W.length) (hi : (W.visits (finRotate W.length i)).1 ≠ s (W.visits i).1) :
    (F (W.visits i).1).row (W.visits i).2 ⊆ clean (W.visits i).1 ∧
      (F (W.visits (finRotate W.length i)).1).row (W.visits (finRotate W.length i)).2 ⊆
        clean (W.visits (finRotate W.length i)).1 := by
  obtain ⟨ha,hb⟩ := W.unmarked_off_cycle i hi
  exact ⟨hRows _ _ ha,hRows _ _ hb⟩

end OverfullWork.ChenShan
