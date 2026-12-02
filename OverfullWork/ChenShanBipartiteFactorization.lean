module

public import OverfullWork.ChenShanRecutFactorization

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph BiUniversalWalkPadding DirectedRobustExpansion
open scoped Classical

universe u v

section

variable {W V : Type*} [Fintype W] [Fintype V]

/-- Image of one side of the simple bipartite core in the ambient multigraph. -/
noncomputable def bipartiteCoreShore (emb : W ↪ V) (side : W → Bool) (b : Bool) : Finset V :=
  (univ.filter (fun w => side w = b)).map emb

/-- The input graph and bipartite core in §5.1. The exterior keeps its own
edge copies, including copies parallel to edges of the simple core. -/
structure BipartiteFactorizationHost (emb : W ↪ V) (H : SimpleGraph V)
    [DecidableRel H.Adj] (M : MultiGraph V) (side : W → Bool)
    (m k a : ℕ) (ν τ : ℝ) : Prop where
  balanced : ∀ b, Fintype.card (Side side b) = m
  crossing : ∀ x y, H.Adj x y →
    (x ∈ bipartiteCoreShore emb side false ∧ y ∈ bipartiteCoreShore emb side true) ∨
      (x ∈ bipartiteCoreShore emb side true ∧ y ∈ bipartiteCoreShore emb side false)
  expansion : BipartiteExpandsAt ⟨fun x y => H.Adj (emb x) (emb y)⟩ side
    ⌈ν*(m:ℝ)⌉₊ ⌈τ*(m:ℝ)⌉₊
  even_order : Even (Fintype.card V)
  regular : ∀ x, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree x = k
  min_degree : ∀ x : W, k-a ≤ H.degree (emb x)
  exterior_colouring : Nonempty (M.EdgeColoring k)

variable {emb : W ↪ V} {H : SimpleGraph V} [DecidableRel H.Adj] {M : MultiGraph V}
  {side : W → Bool} {m k a : ℕ} {ν τ : ℝ}

local notation "A" => bipartiteCoreShore emb side false
local notation "B" => bipartiteCoreShore emb side true
local notation "U" => (A ∪ B)

private theorem mem_bipartiteCoreShore {b : Bool} {x : V} :
    x ∈ bipartiteCoreShore emb side b ↔ ∃ w, side w = b ∧ emb w = x := by
  simp [bipartiteCoreShore]

private theorem bipartiteCoreShore_disjoint : Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨v,hv,rfl⟩ := mem_bipartiteCoreShore.mp hx
  obtain ⟨w,hw,he⟩ := mem_bipartiteCoreShore.mp hy
  have he' := emb.injective he
  rw [he',hv] at hw
  cases hw

private theorem mem_bipartiteCore (w : W) : emb w ∈ U := by
  have h : emb w ∈ bipartiteCoreShore emb side (side w) :=
    mem_bipartiteCoreShore.mpr ⟨w,rfl,rfl⟩
  cases hh : side w with
  | false => exact mem_union_left _ (hh ▸ h)
  | true => exact mem_union_right _ (hh ▸ h)

private theorem bipartite_host_degrees (P : BipartiteFactorizationHost emb H M side m k a ν τ)
    (w : W) :
    let D : Digraph W := ⟨fun x y => H.Adj (emb x) (emb y)⟩
    inDegree D w = H.degree (emb w) ∧ H.degree (emb w) ≤ m := by
  intro D
  let S := univ.filter (fun x : W => D.Adj x w)
  have hSide {x : V} (hx : H.Adj x (emb w)) :
      x ∈ bipartiteCoreShore emb side (!side w) := by
    have hThis : emb w ∈ bipartiteCoreShore emb side (side w) :=
      mem_bipartiteCoreShore.mpr ⟨w,rfl,rfl⟩
    have hDis : Disjoint A B := bipartiteCoreShore_disjoint
    rcases P.crossing x (emb w) hx with ⟨hl,hr⟩ | ⟨hr,hl⟩
    · cases hh : side w with
      | false => exact (Finset.disjoint_left.mp hDis (hh ▸ hThis) hr).elim
      | true => exact hl
    · cases hh : side w with
      | false => exact hr
      | true => exact (Finset.disjoint_left.mp hDis hl (hh ▸ hThis)).elim
  have hMap : S.map emb = H.neighborFinset (emb w) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact (H.mem_neighborFinset (emb w) _).mpr ((mem_filter.mp hy).2).symm
    · intro hx
      have he := ((H.mem_neighborFinset (emb w) _).mp hx).symm
      obtain ⟨y,_,rfl⟩ := mem_bipartiteCoreShore.mp (hSide he)
      exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  have hDegree : inDegree D w = S.card := by
    rw [inDegree,inNeighbours]
    apply congrArg Finset.card
    exact Finset.filter_congr_decidable _ _ _
  refine ⟨?_,?_⟩
  · exact hDegree.trans ((card_map (s := S) emb).symm.trans (congrArg Finset.card hMap |>.trans (card_neighborFinset_eq_degree _ _)))
  · rw [← card_neighborFinset_eq_degree]
    exact (card_le_card (fun x hx => hSide ((H.mem_neighborFinset (emb w) _).mp hx).symm)).trans
      (by rw [bipartiteCoreShore,card_map,← side_card_eq_filter,P.balanced])

private theorem bipartite_host_order (P : BipartiteFactorizationHost emb H M side m k a ν τ) :
    Fintype.card V = 2*m + Uᶜ.card := by
  have hCard (b : Bool) : (bipartiteCoreShore emb side b).card = m := by
    rw [bipartiteCoreShore,card_map,← side_card_eq_filter,P.balanced]
  have h := card_compl_add_card U
  rw [card_union_of_disjoint bipartiteCoreShore_disjoint,hCard,hCard] at h
  omega

end

set_option maxHeartbeats 650000 in
/-- Proposition 5.2 in the simple-core plus exterior representation.
The numerical thresholds of the recut are chosen before the graph or its colors. -/
theorem proposition52_bipartite_factorization
    (α β : ℝ) (z : ℕ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ ν τ : ℝ, 0 < ν → ν ≤ τ → τ ≤ τ₀ →
    ∃ (ε : ℝ) (m₀ : ℕ), 0 < ε ∧
      ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V]
        (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
        (M : MultiGraph V) (side : W → Bool) (m k a : ℕ) (Z₀ : Finset V),
        let A := bipartiteCoreShore emb side false
        let B := bipartiteCoreShore emb side true
        let U := A ∪ B
        BipartiteFactorizationHost emb H M side m k a ν τ →
        m₀ ≤ m → α*m ≤ (k:ℝ) → (a:ℝ) ≤ ε*m → (Uᶜ.card:ℝ) ≤ ε*m → Z₀.card ≤ z →
        (∀ x ∉ U, x ∉ Z₀ →
          β*k ≤ (M.degreeInto U x:ℝ) ∧
          (M.degreeInto U x - (M.neighboursInto U x).card ≤ a ∨
            β*k ≤ min ((M.neighboursInto A x).card:ℝ) ((M.neighboursInto B x).card:ℝ))) →
        ∃ C : (M.addCopies (MultiGraph.ofSimpleGraph H)).EdgeColoring k, C.IsFactorization := by
  let d := min (α/2) 1
  have hd : 0 < d := lt_min (by positivity) zero_lt_one
  refine ⟨d/64,by positivity,?_⟩
  intro ν τ hν hντ hτ
  let p := min β 1
  have hp : 0 < p := lt_min hβ zero_lt_one
  let cut := min (ν/16) (d/32)
  have hcut : 0 < cut := lt_min (by positivity) (by positivity)
  let reserve := min 1 ((min (cut/4) ((d/4)/4)/4)/40)
  have hreserve : 0 < reserve := lt_min zero_lt_one
    (div_pos (div_pos (lt_min (by positivity) (by positivity)) (by norm_num)) (by norm_num))
  obtain ⟨cap,N,Nk,hCap,hFact⟩ :=
    ExpandedCycleVisit.exists_factorization_from_sampled_recut_host.{u,v} ν τ d cut
      1 1 1 1 z 802 (by decide) p (p/2) (3/α) 2 1 reserve
      hν hd (min_le_right _ _) hντ (by linarith only [hτ])
      hcut (min_le_left _ _) (min_le_right _ _) (by decide) (by decide)
      hp (min_le_right _ _) (by positivity) le_rfl (by positivity) (by norm_num)
      zero_lt_one hreserve (min_le_left _ _) (min_le_right _ _)
  let ε := min (cap*α) (min (α/2) 1)
  have hε : 0 < ε := lt_min (mul_pos hCap hα) (lt_min (by positivity) zero_lt_one)
  refine ⟨ε,max 1 (max N ⌈(Nk:ℝ)/α⌉₊),hε,?_⟩
  intro W V _ _ emb H _ M side m k a Z₀ A B U P hm hk ha hZ hz hRows
  have hm₁ : 1 ≤ m := (le_max_left _ _).trans hm
  have hN : N ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hNk : Nk ≤ k := by
    have hh : ⌈(Nk:ℝ)/α⌉₊ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
    have hr : (Nk:ℝ)/α ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hh)
    have hReal : (Nk:ℝ) ≤ (k:ℝ) :=
      ((div_le_iff₀ hα).mp hr).trans (by simpa only [mul_comm] using hk)
    exact_mod_cast hReal
  have haBound := ha.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _) : ε ≤ α/2) (Nat.cast_nonneg (α := ℝ) m))
  have hZBound := hZ.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _) : ε ≤ 1) (Nat.cast_nonneg (α := ℝ) m))
  have hCap' : (a:ℝ) ≤ cap*k := by
    calc
      _ ≤ (cap*α)*m := ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk hCap.le
  have hW : Nonempty W := by
    have hs := P.balanced false
    have h : 0 < Fintype.card (Side side false) := hs.symm ▸ hm₁
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp h
    exact ⟨w.val⟩
  let w₀ := Classical.choice hW
  let _ : Nonempty V := ⟨emb w₀⟩
  have hdw (w : W) : (H.degree (emb w):ℝ) + a ≥ (k:ℝ) := by
    exact_mod_cast (show k ≤ H.degree (emb w)+a by have := P.min_degree w; omega)
  have hdmin (w : W) : d*m ≤ (inDegree ⟨fun x y => H.Adj (emb x) (emb y)⟩ w:ℝ) := by
    rw [(bipartite_host_degrees P w).1]
    have hh := mul_le_mul_of_nonneg_right (min_le_left (α/2) 1) (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hh,hk,haBound,hdw w]
  have hUpper : (k:ℝ) ≤ 2*m := by
    have h := hdw w₀
    have hdm : (H.degree (emb w₀):ℝ) ≤ m := by exact_mod_cast (bipartite_host_degrees P w₀).2
    linarith only [h,hdm,haBound,hk]
  have hOrder : (Fintype.card V:ℝ) ≤ (3/α)*k := by
    have hc : (Fintype.card V:ℝ) = 2*m+(Uᶜ.card:ℝ) := by exact_mod_cast bipartite_host_order P
    have hh : (m:ℝ) ≤ k/α := (le_div_iff₀ hα).mpr (by simpa only [mul_comm] using hk)
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith only [hc,hZBound,hh]
  have hExt (x : V) (hx : x ∈ U) : M.degree x ≤ a := by
    obtain ⟨b,hb⟩ : ∃ b, x ∈ bipartiteCoreShore emb side b :=
      (mem_union.mp hx).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    obtain ⟨w,_,rfl⟩ := mem_bipartiteCoreShore.mp hb
    have hh := P.regular (emb w)
    rw [MultiGraph.degree_addCopies,MultiGraph.degree_ofSimpleGraph] at hh
    have hm' := P.min_degree w
    omega
  apply hFact emb H M side m k a Z₀ hN hNk hCap' P.balanced P.crossing P.expansion hdmin hUpper
    hOrder P.even_order P.regular hExt P.exterior_colouring ?_ hz
  intro x hx hz'
  obtain ⟨hc,hrow⟩ := hRows x hx hz'
  have hp' := mul_le_mul_of_nonneg_right (min_le_left β 1) (Nat.cast_nonneg (α := ℝ) k)
  exact ⟨hp'.trans hc,hrow.imp_right (hp'.trans ·)⟩

/-- Theorem 5.1. A bounded exceptional set needs no extra conditions
on its rows, since all of its vertices can be designated special. -/
theorem theorem51_bipartite_factorization (α : ℝ) (z : ℕ) (hα : 0 < α) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ ν τ : ℝ, 0 < ν → ν ≤ τ → τ ≤ τ₀ →
    ∃ (ε : ℝ) (m₀ : ℕ), 0 < ε ∧
      ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V]
        (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
        (M : MultiGraph V) (side : W → Bool) (m k a : ℕ),
        let U := bipartiteCoreShore emb side false ∪ bipartiteCoreShore emb side true
        BipartiteFactorizationHost emb H M side m k a ν τ →
        m₀ ≤ m → α*m ≤ (k:ℝ) → (a:ℝ) ≤ ε*m → Uᶜ.card ≤ z →
        ∃ C : (M.addCopies (MultiGraph.ofSimpleGraph H)).EdgeColoring k, C.IsFactorization := by
  obtain ⟨τ₀,hτ₀,hProp⟩ := proposition52_bipartite_factorization.{u,v} α 1 z hα zero_lt_one
  refine ⟨τ₀,hτ₀,?_⟩
  intro ν τ hν hντ hτ
  obtain ⟨ε,N,hε,hFact⟩ := hProp ν τ hν hντ hτ
  refine ⟨ε,max N ⌈(z:ℝ)/ε⌉₊,hε,?_⟩
  intro W V _ _ emb H _ M side m k a U P hm hk ha hZ
  have hCeil : ⌈(z:ℝ)/ε⌉₊ ≤ m := (le_max_right _ _).trans hm
  have hz : (z:ℝ) ≤ ε*m := by
    have hh : (z:ℝ)/ε ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hCeil)
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hh
  exact hFact emb H M side m k a Uᶜ P ((le_max_left _ _).trans hm) hk ha
    ((by exact_mod_cast hZ : (Uᶜ.card:ℝ) ≤ z).trans hz) hZ
    (fun x hx hxc => (hxc (mem_compl.mpr hx)).elim)

end OverfullWork.ChenShan
