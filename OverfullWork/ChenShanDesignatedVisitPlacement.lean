module

public import OverfullWork.ChenShanDisjointPaletteSampling
public import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- After placement, equalize the refinement classes of a cluster by
moving only untouched vertices from the designated visit. Every added
vertex remains in the designated class. The cells are filled by
disjoint parts of its surplus. -/
theorem exists_equalize_designated_visit {V I : Type*} [Fintype I]
    (B : I → Finset V) (hDis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (k : I) (U : Finset V) (m : ℕ)
    (hAdded : U ⊆ B k) (hAddedSize : U.card ≤ m)
    (hTotal : (∑ i, (B i).card) = Fintype.card I*m)
    (hSmall : ∀ i ≠ k, (B i).card ≤ m) :
    ∃ C : I → Finset V,
      (∀ i, (C i).card = m) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      univ.biUnion C = univ.biUnion B ∧
      U ⊆ C k ∧ C k ⊆ B k ∧ (B k \ C k).card = (B k).card-m ∧
      (∀ i ≠ k, B i ⊆ C i ∧ C i \ B i ⊆ B k \ U ∧ Disjoint (C i) U ∧
        (C i \ B i).card = m-(B i).card) := by
  let L := univ.erase k
  let d (i : I) := if i = k then 0 else m-(B i).card
  have hOne (i : I) (hi : i ∈ L) : d i+(B i).card = m := by
    have hi' := (mem_erase.mp hi).1
    simpa [d,hi'] using Nat.sub_add_cancel (hSmall i hi')
  have hSumAdd : (∑ i ∈ L, d i)+(∑ i ∈ L, (B i).card) = L.card*m := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ L, m := sum_congr rfl hOne
      _ = _ := by simp
  have hSizeAdd : L.card+1 = Fintype.card I := by
    let _ : Nonempty I := ⟨k⟩
    have hPos : 0 < Fintype.card I := Fintype.card_pos
    simp only [L,card_erase_of_mem (mem_univ k),card_univ]
    exact Nat.sub_add_cancel hPos
  have hTotL : (∑ i ∈ L, (B i).card)+(B k).card = Fintype.card I*m := by
    rw [sum_erase_add _ _ (mem_univ k),hTotal]
  have hSum : (∑ i, d i) = ∑ i ∈ L, d i := by
    have h := sum_erase_add (univ : Finset I) d (mem_univ k)
    simpa [L,d] using h.symm
  have hSurplus : (∑ i, d i)+m = (B k).card := by
    rw [hSum]
    rw [← hSizeAdd,add_mul,one_mul] at hTotL
    omega
  have hAvailable : (∑ i, d i) ≤ Fintype.card (B k \ U : Finset V) := by
    rw [Fintype.card_coe,card_sdiff_of_subset hAdded]
    omega
  obtain ⟨D,hD,hDD⟩ := exists_disjoint_palette_seeds (W := (B k \ U : Finset V)) d hAvailable
  let T (i : I) := (D i).map (Function.Embedding.subtype _)
  have hT (i : I) : T i ⊆ B k \ U := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property
  have hTCard (i : I) : (T i).card = d i := by simpa only [T,card_map] using hD i
  have hTDis : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,ha'⟩ := mem_map.mp hx
    obtain ⟨b,hb,hb'⟩ := mem_map.mp hy
    have hEq := (Function.Embedding.subtype _).injective (ha'.trans hb'.symm)
    exact disjoint_left.mp (hDD hij) ha (hEq.symm ▸ hb)
  let M := univ.biUnion T
  have hM : M ⊆ B k \ U := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact hT i hi
  have hMCard : M.card = ∑ i, d i := by
    rw [card_biUnion (fun _ _ _ _ hij => hTDis hij)]
    simp only [hTCard]
  have hTk : T k = ∅ := card_eq_zero.mp (by simp [hTCard,d])
  let C (i : I) := if i = k then B k \ M else B i ∪ T i
  have hCT (i : I) (hi : i ≠ k) : C i = B i ∪ T i := by simp [C,hi]
  have hCk : C k = B k \ M := by simp [C]
  have hBT (i j : I) (hi : i ≠ k) : Disjoint (B i) (T j) :=
    (hDis hi).mono Subset.rfl ((hT j).trans sdiff_subset)
  have hBti (i : I) (hi : i ≠ k) : B i ⊆ C i := by rw [hCT i hi]; exact subset_union_left
  have hCt (i : I) (hi : i ≠ k) : T i ⊆ C i := by rw [hCT i hi]; exact subset_union_right
  have hTC (i : I) : T i ⊆ M := subset_biUnion_of_mem T (mem_univ i)
  have hSize (i : I) : (C i).card = m := by
    by_cases hi : i = k
    · subst i
      rw [hCk,card_sdiff_of_subset (hM.trans sdiff_subset),hMCard]
      omega
    · rw [hCT i hi,card_union_of_disjoint (hBT i i hi),hTCard]
      simp [d,hi,Nat.add_sub_of_le (hSmall i hi)]
  have hCSub : C k ⊆ B k := hCk ▸ sdiff_subset
  refine ⟨C,hSize,?_,?_,?_,hCSub,by rw [card_sdiff_of_subset hCSub,hSize],?_⟩
  · intro i j hij
    by_cases hi : i = k
    · subst i
      rw [hCk,hCT j (Ne.symm hij),disjoint_union_right]
      exact ⟨(hDis hij).mono_left sdiff_subset,disjoint_left.mpr
        (fun _ hx hy => (mem_sdiff.mp hx).2 (hTC j hy))⟩
    by_cases hj : j = k
    · subst j
      rw [hCT i hi,hCk,disjoint_union_left]
      exact ⟨(hDis hi).mono_right sdiff_subset,disjoint_left.mpr
        (fun _ hx hy => (mem_sdiff.mp hy).2 (hTC i hx))⟩
    rw [hCT i hi,hCT j hj,disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨hDis hij,hBT i j hi⟩,⟨(hBT j i hj).symm,hTDis hij⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      by_cases hik : i = k
      · subst i
        rw [hCk] at hi
        exact mem_biUnion.mpr ⟨k,mem_univ _,(mem_sdiff.mp hi).1⟩
      · rw [hCT i hik,mem_union] at hi
        exact hi.elim (fun hb => mem_biUnion.mpr ⟨i,mem_univ _,hb⟩)
          (fun ht => mem_biUnion.mpr ⟨k,mem_univ _,(mem_sdiff.mp (hT i ht)).1⟩)
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      by_cases hik : i = k
      · subst i
        by_cases hm : x ∈ M
        · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hm
          have hjk : j ≠ k := by
            rintro rfl
            rw [hTk] at hj
            exact notMem_empty _ hj
          exact mem_biUnion.mpr ⟨j,mem_univ _,hCt j hjk hj⟩
        · exact mem_biUnion.mpr ⟨k,mem_univ _,hCk ▸ mem_sdiff.mpr ⟨hi,hm⟩⟩
      · exact mem_biUnion.mpr ⟨i,mem_univ _,hBti i hik hi⟩
  · intro x hx
    rw [hCk]
    exact mem_sdiff.mpr ⟨hAdded hx,fun h => (mem_sdiff.mp (hM h)).2 hx⟩
  · intro i hi
    refine ⟨hBti i hi,?_,?_,by rw [card_sdiff_of_subset (hBti i hi),hSize]⟩
    · intro x hx
      obtain ⟨hc,hb⟩ := mem_sdiff.mp hx
      rw [hCT i hi,mem_union] at hc
      exact hT i (hc.resolve_left hb)
    · rw [hCT i hi,disjoint_union_left]
      exact ⟨(hDis hi).mono_right hAdded,disjoint_left.mpr
        (fun _ hx hu => (mem_sdiff.mp (hT i hx)).2 hu)⟩


/-- Initially place the extra vertices in eligible designated cells
with a common capacity, while keeping one fixed index free. The
finite matching is between extra vertices and the available slots. -/
theorem exists_capped_designated_placement {E I : Type*} [Fintype E]
    (eligible : E → Finset I) (avoid : I) (cap : ℕ)
    (hCap : ∀ x, Fintype.card E ≤ ((eligible x).erase avoid).card*cap) :
    ∃ f : E → I, (∀ x, f x ∈ eligible x ∧ f x ≠ avoid) ∧
      ∀ i, ((univ : Finset E).filter (fun x => f x = i)).card ≤ cap := by
  let slots (x : E) := ((eligible x).erase avoid) ×ˢ (univ : Finset (Fin cap))
  have hHall (X : Finset E) : X.card ≤ (X.biUnion slots).card := by
    rcases X.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simp [h]
    · exact (card_le_univ X).trans ((by simpa [slots,card_product] using hCap x :
        Fintype.card E ≤ (slots x).card).trans
        (card_le_card (subset_biUnion_of_mem slots hx)))
  obtain ⟨F,hInj,hF⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective slots).mp hHall
  let f (x : E) := (F x).1
  refine ⟨f,?_,?_⟩
  · intro x
    have h := mem_erase.mp (mem_product.mp (hF x)).1
    exact ⟨h.2,h.1⟩
  · intro i
    let X := (univ : Finset E).filter (fun x => f x = i)
    have hInj' : Function.Injective (fun x : X => (F x.val).2) := by
      intro x y h
      have hx := (mem_filter.mp x.property).2
      have hy := (mem_filter.mp y.property).2
      apply Subtype.ext
      apply hInj
      exact Prod.ext (hx.trans hy.symm) h
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ hInj'

/-- The capacity in §5.1.3 remains valid after excluding the protected
index. Here the eligibility lower bound `g` is the paper's γh. -/
theorem chenShan_designated_placement_capacity {E I : Type*} [Fintype E]
    (eligible : E → Finset I) (avoid : I) (g : ℝ)
    (hg : 2 ≤ g) (hEligible : ∀ x, g ≤ ((eligible x).card : ℝ)) :
    ∃ f : E → I, (∀ x, f x ∈ eligible x ∧ f x ≠ avoid) ∧
      ∀ i, ((univ : Finset E).filter (fun x => f x = i)).card ≤
        ⌈4*(Fintype.card E:ℝ)/g⌉₊ + 1 := by
  let cap := ⌈4*(Fintype.card E:ℝ)/g⌉₊ + 1
  apply exists_capped_designated_placement eligible avoid cap
  intro x
  have hErase : (eligible x).card ≤ ((eligible x).erase avoid).card+1 := by
    by_cases hx : avoid ∈ eligible x
    · rw [card_erase_of_mem hx]
      omega
    · simp [erase_eq_of_notMem hx]
  have hEraseR : (g/2:ℝ) ≤ (((eligible x).erase avoid).card : ℝ) := by
    have h : ((eligible x).card : ℝ) ≤ (((eligible x).erase avoid).card : ℝ)+1 := by
      exact_mod_cast hErase
    linarith only [h,hg,hEligible x]
  have hgPos : 0 < g := by linarith only [hg]
  have hCeil : 4*(Fintype.card E:ℝ)/g ≤ (cap:ℝ) := by
    dsimp [cap]
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.le_ceil _).trans (by linarith)
  have hProd := (div_le_iff₀ hgPos).mp hCeil
  have hMul := mul_le_mul_of_nonneg_right hEraseR (Nat.cast_nonneg (α := ℝ) cap)
  have hFinal : (Fintype.card E:ℝ) ≤ (((eligible x).erase avoid).card : ℝ)*cap := by
    linarith only [hProd,hMul,Nat.cast_nonneg (α := ℝ) (Fintype.card E),
      show (g/2)*(cap:ℝ) = ((cap:ℝ)*g)/2 by ring]
  exact_mod_cast hFinal

end OverfullWork.ChenShan
