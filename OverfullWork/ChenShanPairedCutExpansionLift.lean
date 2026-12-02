module

public import OverfullWork.KLOSRobustComponents

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore
open scoped Classical

variable {I V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a target cluster with enough dense source pairs, too many
vertices of small degree into a tested set would contradict the
density bound on a subset of that target cluster. -/
theorem paired_cut_cluster_bad_degree_bound (cluster : I → Finset V)
    (hDisjoint : Pairwise fun i j => Disjoint (cluster i) (cluster j))
    (S : Finset V) (j : I) (P : Finset I) (b : ℕ) (hb : 0 < b)
    (d s q : ℝ) (hd : 0 ≤ d) (_hs : 0 ≤ s)
    (hSize : ∀ i ∈ P, s ≤ (S ∩ cluster i).card)
    (hDense : ∀ i ∈ P, ∀ Z ⊆ cluster j, b ≤ Z.card →
      d*((S ∩ cluster i).card:ℝ)*(Z.card:ℝ) ≤ (incidences G (S ∩ cluster i) Z:ℝ))
    (hThreshold : q ≤ d*s*(P.card:ℝ)) :
    ((cluster j).filter fun v => (neighboursIn G S v:ℝ) < q).card < b := by
  let Z := (cluster j).filter (fun v => (neighboursIn G S v:ℝ) < q)
  by_contra! hMany
  have hPos : 0 < Z.card := hb.trans_le hMany
  have hPairwise : (P : Set I).PairwiseDisjoint (fun i => S ∩ cluster i) := by
    intro i _ k _ hik
    exact (hDisjoint hik).mono inter_subset_right inter_subset_right
  let T := P.biUnion (fun i => S ∩ cluster i)
  have hSub : T ⊆ S := by
    intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact (mem_inter.mp hi).1
  have hUnion : incidences G T Z = ∑ i ∈ P, incidences G (S ∩ cluster i) Z := by
    rw [incidences_comm G T Z]
    unfold incidences
    rw [sum_biUnion hPairwise]
    exact sum_congr rfl (fun i _ => incidences_comm G Z (S ∩ cluster i))
  have hLower : d*s*(P.card:ℝ)*(Z.card:ℝ) ≤ (incidences G T Z:ℝ) := by
    rw [hUnion,Nat.cast_sum]
    calc
      _ = ∑ _ ∈ P, d*s*(Z.card:ℝ) := by simp only [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSize i hi) hd)
          (Nat.cast_nonneg _)).trans (hDense i hi Z (filter_subset _ _) hMany)
  have hUpper : (incidences G S Z:ℝ) < q*(Z.card:ℝ) := by
    unfold incidences
    push_cast
    calc
      _ < ∑ _ ∈ Z, q := sum_lt_sum_of_nonempty (card_pos.mp hPos) (fun v hv => (mem_filter.mp hv).2)
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
  have hMono : (incidences G T Z:ℝ) ≤ incidences G S Z := by
    exact_mod_cast incidences_mono G hSub (Subset.rfl : Z ⊆ Z)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hThreshold (Nat.cast_nonneg _)).trans
    (hLower.trans hMono))) hUpper

/-- The union of target clusters keeps its robust-neighbor surplus
after paying the per-cluster cost of the low-degree exceptions. -/
theorem paired_cut_target_surplus (cluster : I → Finset V)
    (S B : Finset V) (T : Finset I) (b r q : ℝ)
    (hTargets : S.card+r+T.card*b ≤ (T.biUnion (fun i => B ∩ cluster i)).card)
    (hBad : ∀ i ∈ T, (((cluster i).filter fun v => (neighboursIn G S v:ℝ) < q).card:ℝ) ≤ b) :
    S.card+r ≤ (B.filter (fun v => q ≤ (neighboursIn G S v:ℝ))).card := by
  let W := T.biUnion (fun i => B ∩ cluster i)
  let bad (v : V) := (neighboursIn G S v:ℝ) < q
  let L := W.filter bad
  have hSub : W ⊆ B := by
    intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact (mem_inter.mp hi).1
  have hMass : (L.card:ℝ) ≤ (T.card:ℝ)*b := by
    unfold L W
    rw [filter_biUnion]
    have hCard : (((T.biUnion fun i => (B ∩ cluster i).filter bad).card : ℕ):ℝ) ≤
        ∑ i ∈ T, (((B ∩ cluster i).filter bad).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s := T) (t := fun i => (B ∩ cluster i).filter bad))
    refine hCard.trans ?_
    calc
      _ ≤ ∑ _ ∈ T, b := by
        apply sum_le_sum
        intro i hi
        have hFilter : (B ∩ cluster i).filter bad ⊆ (cluster i).filter bad :=
          filter_subset_filter _ inter_subset_right
        exact (by exact_mod_cast card_le_card hFilter : (((B ∩ cluster i).filter bad).card:ℝ) ≤
          ((cluster i).filter bad).card).trans (hBad i hi)
      _ = _ := by simp
  have hIn : W.filter (fun v => ¬bad v) ⊆ B.filter (fun v => q ≤ (neighboursIn G S v:ℝ)) := by
    intro v hv
    obtain ⟨hvW,hvG⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hSub hvW,le_of_not_gt hvG⟩
  have hPartition : L.card+(W.filter (fun v => ¬bad v)).card = W.card :=
    card_filter_add_card_filter_not _
  have hEquation : (L.card:ℝ)+((W.filter fun v => ¬bad v).card:ℝ) = W.card := by
    exact_mod_cast hPartition
  have hFinal : ((W.filter fun v => ¬bad v).card:ℝ) ≤
      (B.filter (fun v => q ≤ (neighboursIn G S v:ℝ))).card := by exact_mod_cast card_le_card hIn
  change S.card+r+T.card*b ≤ W.card at hTargets
  linarith only [hMass,hEquation,hFinal,hTargets]

end OverfullWork.ChenShan
