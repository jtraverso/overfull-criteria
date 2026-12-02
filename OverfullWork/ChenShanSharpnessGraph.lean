module

public import OverfullWork.ChenShanPetersenSharpness
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.PetersenSharpness

open Finset SimpleGraph

/-- Clique vertices are indexed by the clique and their place in it.
The five right-hand vertices form the central pentagon. -/
abbrev SharpnessVertex (k : ℕ) := (Fin 4 × Fin k) ⊕ Pent

/-- The sparse link from the second vertex of a clique to the first
vertex of the next clique. -/
def forwardLink {k : ℕ} (x y : Fin 4 × Fin k) : Prop :=
  x.1.val+1 = y.1.val ∧ x.2.val = 1 ∧ y.2.val = 0

/-- The center adjacent to general vertices of a clique. Center zero
has no clique attached to it. -/
def cliqueCenter (i : Fin 4) : Pent := ⟨i.val+1, by omega⟩

/-- Adjacency in the simple graph of Proposition 6.1. -/
def sharpnessAdj {k : ℕ} : SharpnessVertex k → SharpnessVertex k → Prop
  | .inl x, .inl y =>
    (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ forwardLink x y ∨ forwardLink y x
  | .inl x, .inr w => cliqueCenter x.1 = w ∧ 2 ≤ x.2.val
  | .inr w, .inl x => cliqueCenter x.1 = w ∧ 2 ≤ x.2.val
  | .inr w, .inr w' => w' = w+2 ∨ w = w'+2

instance sharpnessAdjDecidable {k : ℕ} : DecidableRel (@sharpnessAdj k) := by
  rintro (x | x) (y | y) <;> unfold sharpnessAdj forwardLink <;> infer_instance

def sharpnessGraph (k : ℕ) : SimpleGraph (SharpnessVertex k) where
  Adj := sharpnessAdj
  symm := ⟨by
    rintro (x | x) (y | y) h
    · rcases h with h | h | h
      · exact Or.inl ⟨h.1.symm,h.2.symm⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | x) h
    · rcases h with h | h | h
      · exact h.2 rfl
      · exact (Nat.succ_ne_self _ h.1).elim
      · exact (Nat.succ_ne_self _ h.1).elim
    · have hn : ∀ w : Pent, w ≠ w+2 := by decide
      exact h.elim (hn x) (hn x)⟩

instance sharpnessGraphDecidable {k : ℕ} : DecidableRel (sharpnessGraph k).Adj :=
  sharpnessAdjDecidable

theorem sharpnessGraph_order (k : ℕ) : Fintype.card (SharpnessVertex k) = 4*k+5 := by
  simp

/-- All vertices reach the central pentagon, which is a single cycle. -/
theorem sharpnessGraph_connected {k : ℕ} (hk : 3 ≤ k) : (sharpnessGraph k).Connected := by
  let G := sharpnessGraph k
  have step (i : Pent) : G.Reachable (.inr i) (.inr (i+2)) :=
    SimpleGraph.Adj.reachable (show sharpnessAdj (k := k) (.inr i) (.inr (i+2)) from Or.inl rfl)
  have toCenter (w : Pent) : G.Reachable (.inr w) (.inr 0) := by
    have h₂ : G.Reachable (.inr 0) (.inr 2) := step 0
    have h₄ : G.Reachable (.inr 0) (.inr 4) := h₂.trans (step 2)
    have h₁ : G.Reachable (.inr 0) (.inr 1) := h₄.trans (step 4)
    have h₃ : G.Reachable (.inr 0) (.inr 3) := h₁.trans (step 1)
    fin_cases w
    · exact SimpleGraph.Reachable.rfl
    · exact h₁.symm
    · exact h₂.symm
    · exact h₃.symm
    · exact h₄.symm
  have anchor (x : SharpnessVertex k) : G.Reachable x (.inr 0) := by
    rcases x with ⟨i,v⟩ | w
    · let u : Fin k := ⟨2,by omega⟩
      have hSpoke : G.Reachable (.inl (i,u)) (.inr (cliqueCenter i)) :=
        SimpleGraph.Adj.reachable (show sharpnessAdj (.inl (i,u)) (.inr (cliqueCenter i)) from
          ⟨rfl,le_rfl⟩)
      have hPath : G.Reachable (.inl (i,v)) (.inl (i,u)) := by
        by_cases he : v = u
        · subst v
          exact SimpleGraph.Reachable.rfl
        · exact SimpleGraph.Adj.reachable
            (show sharpnessAdj (.inl (i,v)) (.inl (i,u)) from Or.inl ⟨rfl,he⟩)
      exact hPath.trans (hSpoke.trans (toCenter (cliqueCenter i)))
    · exact toCenter w
  exact (connected_iff_exists_forall_reachable G).mpr ⟨.inr 0,fun x => (anchor x).symm⟩

private def cliqueEmbedding {k : ℕ} (i : Fin 4) : Fin k ↪ SharpnessVertex k :=
  ⟨fun v => .inl (i,v),fun _ _ he => congrArg Prod.snd (Sum.inl.inj he)⟩

private theorem cliqueCenter_injective : Function.Injective cliqueCenter := by
  intro i j h
  have he := congrArg Fin.val h
  change i.val+1 = j.val+1 at he
  exact Fin.ext (by omega)

private def externalNeighbour {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) (v : Fin k) : Option (SharpnessVertex k) :=
  if h : v.val = 0 ∧ 0 < i.val then
    some (.inl (⟨i.val-1,by omega⟩,⟨1,by have := v.isLt; omega⟩))
  else if h : v.val = 1 ∧ i.val < 3 then
    some (.inl (⟨i.val+1,by omega⟩,⟨0,by have := v.isLt; omega⟩))
  else if 2 ≤ v.val then some (.inr (cliqueCenter i)) else none

private theorem sharpness_clique_neighbours {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) (v : Fin k) :
    (sharpnessGraph k).neighborFinset (.inl (i,v)) =
      ((univ.erase v).map (cliqueEmbedding i)) ∪ (externalNeighbour hk i v).toFinset := by
  ext x
  rw [mem_neighborFinset,mem_union,mem_map]
  cases x with
  | inl x =>
    rcases x with ⟨j,u⟩
    change (_ ∨ _ ∨ _) ↔ _ ∨ _
    unfold externalNeighbour
    by_cases h₀ : v.val = 0 ∧ 0 < i.val
    · rw [dite_eq_left h₀]
      simp only [forwardLink,Option.toFinset_some,mem_singleton,Sum.inl.injEq,
        Prod.mk.injEq,mem_erase,mem_univ,and_true]
      constructor
      · rintro (⟨rfl,hn⟩ | ⟨_,hv,_⟩ | ⟨hj,hu,hv⟩)
        · exact Or.inl ⟨u,Ne.symm hn,rfl⟩
        · omega
        · exact Or.inr ⟨Fin.ext (by change j.val = i.val-1; omega),Fin.ext hu⟩
      · rintro (⟨w,hw,he⟩ | ⟨hj,hu⟩)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
          exact Or.inl ⟨rfl,Ne.symm hw⟩
        · have hj' := congrArg Fin.val hj
          change j.val = i.val-1 at hj'
          exact Or.inr (Or.inr ⟨by omega,congrArg Fin.val hu,h₀.1⟩)
    · rw [dite_eq_right h₀]
      by_cases h₁ : v.val = 1 ∧ i.val < 3
      · rw [dite_eq_left h₁]
        simp only [forwardLink,Option.toFinset_some,mem_singleton,Sum.inl.injEq,
          Prod.mk.injEq,mem_erase,mem_univ,and_true]
        constructor
        · rintro (⟨rfl,hn⟩ | ⟨hj,hv,hu⟩ | ⟨_,_,hv⟩)
          · exact Or.inl ⟨u,Ne.symm hn,rfl⟩
          · exact Or.inr ⟨Fin.ext hj.symm,Fin.ext hu⟩
          · omega
        · rintro (⟨w,hw,he⟩ | ⟨hj,hu⟩)
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
            exact Or.inl ⟨rfl,Ne.symm hw⟩
          · exact Or.inr (Or.inl ⟨(congrArg Fin.val hj).symm,h₁.1,congrArg Fin.val hu⟩)
      · rw [dite_eq_right h₁]
        by_cases h₂ : 2 ≤ v.val <;>
          simp only [ite_eq_left,h₂,ite_false,Option.toFinset_some,Option.toFinset_none,mem_singleton,
            Sum.inl_ne_inr,notMem_empty,or_false,forwardLink,mem_erase,mem_univ,and_true]
        all_goals
          constructor
          · rintro (⟨rfl,hn⟩ | ⟨hj,hv,_⟩ | ⟨hj,_,hv⟩)
            · exact ⟨u,Ne.symm hn,rfl⟩
            · have hJ := j.isLt
              omega
            · omega
          · rintro ⟨w,hw,he⟩
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
            exact Or.inl ⟨rfl,Ne.symm hw⟩
  | inr w =>
    have hNone : ¬ ∃ t ∈ univ.erase v, cliqueEmbedding i t = Sum.inr w := by
      rintro ⟨_,_,he⟩
      cases he
    rw [or_iff_right hNone]
    change (cliqueCenter i = w ∧ 2 ≤ v.val) ↔ (Sum.inr w : SharpnessVertex k) ∈ _
    unfold externalNeighbour
    split
    next h => simp [h.1]
    split
    next h => simp [h.1]
    split
    next h => simp [h,eq_comm]
    next h => simp [h]

/-- A clique vertex has its complete-graph degree and at most one
edge outside its own clique. -/
private theorem sharpness_clique_degree {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) (v : Fin k) :
    (sharpnessGraph k).degree (.inl (i,v)) =
      k-1+(externalNeighbour hk i v).toFinset.card := by
  have hDis : Disjoint ((univ.erase v).map (cliqueEmbedding i)) (externalNeighbour hk i v).toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    unfold externalNeighbour at hy
    split at hy
    next h =>
      have he := Sum.inl.inj (mem_singleton.mp hy)
      have hIndex := congrArg (fun p : Fin 4 × Fin k => p.1.val) he
      change i.val = i.val-1 at hIndex
      omega
    split at hy
    next h =>
      have he := Sum.inl.inj (mem_singleton.mp hy)
      have hIndex := congrArg (fun p : Fin 4 × Fin k => p.1.val) he
      change i.val = i.val+1 at hIndex
      omega
    split at hy
    · exact Sum.inl_ne_inr (mem_singleton.mp hy)
    · exact notMem_empty _ hy
  rw [← card_neighborFinset_eq_degree,sharpness_clique_neighbours hk,card_union_of_disjoint hDis,
    card_map,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

private def centralNeighbours {k : ℕ} (w : Pent) : Finset (SharpnessVertex k) :=
  {.inr (w+2),.inr (w-2)}

private theorem centralNeighbours_card {k : ℕ} (w : Pent) :
    (centralNeighbours (k := k) w).card = 2 := by
  have h : ∀ w : Pent, w+2 ≠ w-2 := by decide
  unfold centralNeighbours
  rw [card_insert_of_notMem,card_singleton]
  exact fun hw => h w (Sum.inr.inj (mem_singleton.mp hw))

private theorem centralNeighbours_iff {k : ℕ} (w x : Pent) :
    (Sum.inr x : SharpnessVertex k) ∈ centralNeighbours w ↔
      (sharpnessGraph k).Adj (.inr w) (.inr x) := by
  simp only [centralNeighbours,mem_insert,mem_singleton,Sum.inr.injEq]
  change (x = w+2 ∨ x = w-2) ↔ (x = w+2 ∨ w = x+2)
  constructor
  · exact fun h => h.imp_right (fun hx => by rw [hx,sub_add_cancel])
  · exact fun h => h.imp_right (fun hx => by rw [hx,add_sub_cancel_right])

/-- The central vertices other than zero have degree two on the cycle
and one neighbor for each of the last `k-2` vertices of their clique. -/
theorem sharpness_center_degree (k : ℕ) (i : Fin 4) :
    (sharpnessGraph k).degree (.inr (cliqueCenter i)) = 2+(k-2) := by
  let S := (univ : Finset (Fin k)).filter (fun v => 2 ≤ v.val)
  let T := centralNeighbours (k := k) (cliqueCenter i)
  have hNeigh : (sharpnessGraph k).neighborFinset (.inr (cliqueCenter i)) =
      T ∪ S.map (cliqueEmbedding i) := by
    ext x
    rw [mem_neighborFinset,mem_union]
    cases x with
    | inr w =>
      have hn : Sum.inr w ∉ S.map (cliqueEmbedding i) := by
        intro hh
        obtain ⟨_,_,he⟩ := mem_map.mp hh
        cases he
      rw [or_iff_left hn]
      exact (centralNeighbours_iff _ _).symm
    | inl x =>
      have hn : Sum.inl x ∉ T := by simp [T,centralNeighbours]
      rw [or_iff_right hn]
      change (_ ∧ _) ↔ Sum.inl x ∈ S.map _
      simp only [S,mem_map,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨he,hv⟩
        exact ⟨x.2,hv,by
          change Sum.inl (i,x.2) = Sum.inl x
          rw [← cliqueCenter_injective he]⟩
      · rintro ⟨v,hv,he⟩
        have he' : (i,v) = x := Sum.inl.inj he
        subst x
        exact ⟨rfl,hv⟩
  have hD : Disjoint T (S.map (cliqueEmbedding i)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨v,_,rfl⟩ := mem_map.mp hy
    change Sum.inl (i,v) ∈ T at hx
    simpa [T,centralNeighbours] using hx
  let e : Fin (k-2) ≃ S :=
    { toFun := fun j => ⟨⟨j.val+2,by have := j.isLt; omega⟩,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
      invFun := fun v => ⟨v.val.val-2,by have := v.val.isLt; have := (mem_filter.mp v.property).2; omega⟩
      left_inv := fun j => Fin.ext (by simp)
      right_inv := fun v => Subtype.ext (Fin.ext (by have := (mem_filter.mp v.property).2; simp only; omega)) }
  have hS : S.card = k-2 := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr e).symm
  rw [← card_neighborFinset_eq_degree,hNeigh,card_union_of_disjoint hD,card_map,centralNeighbours_card,hS]

theorem sharpness_center_zero_degree (k : ℕ) : (sharpnessGraph k).degree (.inr 0) = 2 := by
  have hN : (sharpnessGraph k).neighborFinset (.inr 0) = centralNeighbours (k := k) 0 := by
    ext x
    rw [mem_neighborFinset]
    cases x with
    | inr w => exact (centralNeighbours_iff _ _).symm
    | inl x =>
      have hn : cliqueCenter x.1 ≠ 0 := by intro h; have h' := congrArg Fin.val h; change x.1.val+1=0 at h'; omega
      simp [centralNeighbours,sharpnessGraph,sharpnessAdj,hn]
  rw [← card_neighborFinset_eq_degree,hN,centralNeighbours_card]

theorem sharpnessGraph_maxDegree {k : ℕ} (hk : 3 ≤ k) : (sharpnessGraph k).maxDegree = k := by
  have hUp : ∀ x, (sharpnessGraph k).degree x ≤ k := by
    rintro (⟨i,v⟩ | w)
    · rw [sharpness_clique_degree hk]
      have hc : (externalNeighbour hk i v).toFinset.card ≤ 1 := by cases externalNeighbour hk i v <;> simp
      omega
    · have hCases : ∀ w : Pent, w = 0 ∨ ∃ i, w = cliqueCenter i := by decide
      rcases hCases w with rfl | ⟨i,rfl⟩
      · rw [sharpness_center_zero_degree]
        omega
      · rw [sharpness_center_degree]
        omega
  refine le_antisymm ((sharpnessGraph k).maxDegree_le_of_forall_degree_le k hUp) ?_
  have he := (sharpnessGraph k).degree_le_maxDegree (.inr (cliqueCenter 0))
  rw [sharpness_center_degree] at he
  omega

theorem sharpness_clique_degree_exact {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) (v : Fin k) :
    (sharpnessGraph k).degree (.inl (i,v)) =
      if (i.val = 0 ∧ v.val = 0) ∨ (i.val = 3 ∧ v.val = 1) then k-1 else k := by
  rw [sharpness_clique_degree hk]
  unfold externalNeighbour
  have hi := i.isLt
  split
  next h =>
    rw [Option.toFinset_some,card_singleton,ite_eq_right (by omega)]
    omega
  split
  next h =>
    rw [Option.toFinset_some,card_singleton,ite_eq_right (by omega)]
    omega
  split
  next h =>
    rw [Option.toFinset_some,card_singleton,ite_eq_right (by omega)]
    omega
  next h =>
    rw [Option.toFinset_none,card_empty,add_zero,ite_eq_left (by omega)]

/-- The two path ends are deficient by one and the unattached center
is deficient by `k-2`. The degree sum then gives the claimed size. -/
theorem sharpnessGraph_size {k : ℕ} (hk : 3 ≤ k) :
    (sharpnessGraph k).edgeFinset.card = 2*k*(k+1) := by
  let G := sharpnessGraph k
  let left : SharpnessVertex k := .inl (0,⟨0,by omega⟩)
  let right : SharpnessVertex k := .inl (3,⟨1,by omega⟩)
  let d (x : SharpnessVertex k) : ℕ :=
    (if x = left then 1 else 0) + (if x = right then 1 else 0) + (if x = .inr 0 then k-2 else 0)
  have hDegree (x : SharpnessVertex k) : G.degree x + d x = k := by
    cases x with
    | inl x =>
      rcases x with ⟨i,v⟩
      rw [sharpness_clique_degree_exact hk]
      have hLeft : (Sum.inl (i,v) : SharpnessVertex k) = left ↔ i.val = 0 ∧ v.val = 0 := by
        simp only [left,Sum.inl.injEq,Prod.mk.injEq,Fin.ext_iff]
        rfl
      have hRight : (Sum.inl (i,v) : SharpnessVertex k) = right ↔ i.val = 3 ∧ v.val = 1 := by
        simp only [right,Sum.inl.injEq,Prod.mk.injEq,Fin.ext_iff]
        rfl
      simp only [d,Sum.inl_ne_inr,ite_false,add_zero,hLeft,hRight]
      by_cases hl : i.val = 0 ∧ v.val = 0
      · have hr : ¬ (i.val = 3 ∧ v.val = 1) := by omega
        simp [hl,hr]
        omega
      · by_cases hr : i.val = 3 ∧ v.val = 1
        · simp [hl,hr]
          omega
        · simp only [hl,hr,or_self,ite_false,add_zero]
    | inr w =>
      have hCases : ∀ w : Pent, w = 0 ∨ ∃ i, w = cliqueCenter i := by decide
      rcases hCases w with rfl | ⟨i,rfl⟩
      · simp [G,d,left,right,sharpness_center_zero_degree]
        omega
      · have hn : cliqueCenter i ≠ 0 := by
          intro h
          have hh := congrArg Fin.val h
          change i.val+1 = 0 at hh
          omega
        simp [G,d,left,right,sharpness_center_degree,hn]
        omega
  have hSum : (∑ x, d x) = k := by
    simp [d,sum_add_distrib,show 1+1+(k-2) = k by omega]
  have hh : ∑ x, (G.degree x + d x) = (4*k+5)*k := by
    simp [hDegree,sharpnessGraph_order]
  rw [sum_add_distrib,hSum,G.sum_degrees_eq_twice_card_edges] at hh
  have he : (4*k+5)*k = 2*(2*k*(k+1))+k := by ring
  change 2*(sharpnessGraph k).edgeFinset.card+k = (4*k+5)*k at hh
  rw [he] at hh
  omega

end OverfullWork.ChenShan.PetersenSharpness
