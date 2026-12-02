module

public import OverfullWork.ChenShanHamiltonianRecutWalk
public import OverfullWork.ChenShanAssembledRecut
public import OverfullWork.ChenShanSpecialReservePairs
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion
open scoped Classical

variable {W I : Type*}

/-- The first successor of a boundary copy lies in the required
opening neighborhood for every boundary copy. -/
theorem boundaryNeighbour_next_of_boundary (s : I ≃ I) (r : W ≃ W) (start : I)
    {a : Copy W I} (ha : boundary start a) :
    boundaryNeighbour s start (next s r start a) := by
  rcases a with ⟨w,i,j⟩
  rcases ha with ⟨rfl,rfl⟩
  exact Or.inl ⟨rfl,rfl⟩

/-- The last predecessor of a boundary copy lies in the required
closing neighborhood for every boundary copy. -/
theorem boundaryNeighbour_prev_of_boundary (s : I ≃ I) (r : W ≃ W) (start : I)
    {a : Copy W I} (ha : boundary start a) :
    boundaryNeighbour s start (prev s r start a) := by
  rcases a with ⟨w,i,j⟩
  rcases ha with ⟨rfl,rfl⟩
  exact Or.inr ⟨rfl,rfl⟩

/-- A consecutive interval between two forward boundaries uses only
required pairs in the filling path and in both augmentation cycles. -/
theorem required_pairs_of_boundary_interval
    (s : I ≃ I) (r : W ≃ W) (start : I) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (x : ℕ → Copy W I)
    (hStep : ∀ i < 2*ℓ, x (i+1) = next s r start (x i))
    (hHead : boundary start (x 0)) (hTail : boundary start (x (2*ℓ))) :
    (∀ i < 2*ℓ, required s r start (x i) (x (i+1))) ∧
      ∀ (u : Fin 2) (i j : Fin ℓ), j = i ∨ j = paletteAugmentationNext ℓ u i →
        required s r start (x (2*i.val+if u=0 then 0 else 2)) (x (2*j.val+1)) := by
  have hFill (i : ℕ) (hi : i < 2*ℓ) :
      required s r start (x i) (x (i+1)) := Or.inl (hStep i hi)
  have hFirst : boundaryNeighbour s start (x 1) := by
    rw [show x 1 = next s r start (x 0) from hStep 0 (by omega)]
    exact boundaryNeighbour_next_of_boundary s r start hHead
  have hLastEq : x (2*ℓ-1) = prev s r start (x (2*ℓ)) := by
    have h := hStep (2*ℓ-1) (by omega)
    rw [show 2*ℓ-1+1 = 2*ℓ by omega] at h
    rw [h,prev_next]
  have hLast : boundaryNeighbour s start (x (2*ℓ-1)) := by
    rw [hLastEq]
    exact boundaryNeighbour_prev_of_boundary s r start hTail
  have hClosing : required s r start (x (2*ℓ-1)) (x 0) :=
    Or.inr (Or.inr (Or.inr ⟨hLast,hHead⟩))
  have hOpening : required s r start (x (2*ℓ)) (x 1) :=
    Or.inr (Or.inr (Or.inl ⟨hTail,hFirst⟩))
  exact ⟨hFill,augmentation_pairs_of_successors_and_boundary_replacements x (required s r start)
    (fun a b => (required_symm s r start a b).mp) hFill hClosing hOpening⟩

/-- Successive positions alternate shores, including at a join
between two expanded base traversals. -/
theorem side_along_boundary_interval
    (s : I ≃ I) (r : W ≃ W) (start : I) (side : I → Bool)
    (hSide : ∀ a, side (s a) = !side a)
    (x : ℕ → Copy W I) (length : ℕ)
    (hStep : ∀ i < length, x (i+1) = next s r start (x i))
    (hHead : boundary start (x 0)) :
    ∀ i ≤ length, side (x i).2.1 = if i%2 = 0 then side start else !side start := by
  have hFlip (a : Copy W I) : side (next s r start a).2.1 = !side a.2.1 := by
    rcases a with ⟨w,a,_ | _ | _⟩
    · exact hSide a
    · have h := hSide (s.symm a)
      rw [s.apply_symm_apply] at h
      change side (s.symm a) = !side a
      rw [h,Bool.not_not]
    · exact hSide a
  intro i
  induction i with
  | zero =>
    intro _
    simpa only [Nat.zero_mod,ite_true] using congrArg side hHead.1
  | succ i ih =>
    intro hi
    rw [hStep i (by omega),hFlip,ih (by omega)]
    by_cases hEven : i%2 = 0
    · simp [hEven,show (i+1)%2 ≠ 0 by omega]
    · simp [hEven,show (i+1)%2 = 0 by omega]

/-- The required pairs of either augmentation cycle and the filling
path are among the superregular pairs of the sampled reserves. -/
theorem superregular_pairs_of_boundary_interval
    {V : Type*} [Fintype V]
    (s : I ≃ I) (r : W ≃ W) (start : I) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (x : ℕ → Copy W I)
    (hStep : ∀ i < 2*ℓ, x (i+1) = next s r start (x i))
    (hHead : boundary start (x 0)) (hTail : boundary start (x (2*ℓ)))
    (P : Copy W I → Finset V) (D G : Digraph V) (ε d : ℝ)
    (hAug : ∀ a b, required s r start a b →
      IsLowerSuperregularPair D ε d (P a) (P b))
    (hFill : ∀ a b, required s r start a b →
      IsLowerSuperregularPair G ε d (P a) (P b)) :
    (∀ i < 2*ℓ, IsLowerSuperregularPair G ε d (P (x i)) (P (x (i+1)))) ∧
      ∀ (u : Fin 2) (i j : Fin ℓ), j = i ∨ j = paletteAugmentationNext ℓ u i →
        IsLowerSuperregularPair D ε d
          (P (x (2*i.val+if u=0 then 0 else 2))) (P (x (2*j.val+1))) := by
  obtain ⟨hF,hA⟩ := required_pairs_of_boundary_interval s r start hℓ x hStep hHead hTail
  exact ⟨fun i hi => hFill _ _ (hF i hi),fun u i j h => hAug _ _ (hA u i j h)⟩

/-- A shift by a whole number of expanded base traversals takes a
fine boundary to another fine boundary, with wraparound. -/
theorem cycleOrder_boundary_multiple {h f : ℕ} (hh : 0 < h) (hf : 0 < f)
    (base : Fin h ≃ I) (s : I ≃ I) (w : Fin f) (width : ℕ) :
    boundary (base ⟨0,hh⟩)
      (cycleOrder base s (canonicalSpecialPosition hf (by omega : 0 < h*3) w (width*(h*3)))) := by
  let w' : Fin f := ⟨(w.val+width)%f,Nat.mod_lt _ hf⟩
  have hPosition : canonicalSpecialPosition hf (by omega : 0 < h*3) w (width*(h*3)) =
      canonicalSpecialPosition hf (by omega : 0 < h*3) w' 0 := by
    apply Fin.ext
    change (w.val*(h*3)+width*(h*3)) % (f*(h*3)) = (w'.val*(h*3)+0) % (f*(h*3))
    rw [← Nat.add_mul,add_zero,Nat.mul_mod_mul_right]
    exact (Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right w'.isLt (by omega))).symm
  rw [hPosition,cycleOrder_interval_head hh hf]
  exact ⟨rfl,rfl⟩

/-- One expanded traversal gives the fine intervals, and a whole
number of successive traversals gives each coarse interval. The same
required-pair proof applies at both scales. -/
theorem cycleOrder_required_on_intervals {h f ℓ : ℕ}
    (hh : 0 < h) (hf : 0 < f) (hℓ : 0 < ℓ)
    (base : Fin h ≃ I) (s : I ≃ I) (hBase : ∀ a, base (finRotate h a) = s (base a))
    (w : Fin f) (width : ℕ) (hLength : 2*ℓ = width*(h*3)) :
    let x (i : ℕ) := cycleOrder base s (canonicalSpecialPosition hf (by omega : 0 < h*3) w i)
    let requiredPair := required s (finRotate f) (base ⟨0,hh⟩)
    (∀ i < 2*ℓ, requiredPair (x i) (x (i+1))) ∧
      ∀ (u : Fin 2) (i j : Fin ℓ), j = i ∨ j = paletteAugmentationNext ℓ u i →
        requiredPair (x (2*i.val+if u=0 then 0 else 2)) (x (2*j.val+1)) := by
  intro x requiredPair
  apply required_pairs_of_boundary_interval s (finRotate f) _ hℓ x
  · intro i _
    dsimp only [x]
    rw [canonicalSpecialPosition_succ,cycleOrder_succ hh hf base s hBase]
  · dsimp only [x]
    rw [cycleOrder_interval_head hh hf]
    exact ⟨rfl,rfl⟩
  · dsimp only [x]
    rw [hLength]
    exact cycleOrder_boundary_multiple hh hf base s w width

/-- In a run of consecutive fine intervals, every copy with a
label in the run lies in its interior once the fine boundaries
are excluded. This applies to a singleton run and to a coarse group. -/
theorem cycleOrder_interior_of_label_range {h f : ℕ}
    (hh : 0 < h) (hf : 0 < f) (base : Fin h ≃ I) (s : I ≃ I)
    (first : Fin f) (width : ℕ) (b : Copy (Fin f) I)
    (hLower : first.val ≤ b.1.val) (hUpper : b.1.val < first.val+width)
    (hInterior : ¬ boundary (base ⟨0,hh⟩) b) :
    ∃ i, 0 < i ∧ i < width*(h*3) ∧
      cycleOrder base s (canonicalSpecialPosition hf (by omega : 0 < h*3) first i) = b := by
  obtain ⟨⟨w,p⟩,rfl⟩ := ((finProdFinEquiv : Fin f × Fin (h*3) ≃ Fin (f*(h*3))).trans
    (cycleOrder base s)).surjective b
  simp only [Equiv.trans_apply,cycleOrder,Equiv.prodCongr_apply,Equiv.symm_apply_apply,
    Prod.map_fst] at hLower hUpper
  change first.val ≤ w.val at hLower
  change w.val < first.val+width at hUpper
  have hp : 0 < p.val := by
    by_contra! hNotPos
    have hpZero : p.val = 0 := Nat.eq_zero_of_le_zero hNotPos
    apply hInterior
    change boundary (base ⟨0,hh⟩) (cycleOrder base s (finProdFinEquiv (w,p)))
    rw [← canonicalSpecialPosition_of_lt hf (by omega : 0 < h*3) w p,hpZero,
      cycleOrder_interval_head hh hf]
    exact ⟨rfl,rfl⟩
  have hPosLt := p.isLt
  let i := (w.val-first.val)*(h*3)+p.val
  have hWidth := Nat.mul_le_mul_right (h*3) (show w.val-first.val+1 ≤ width by omega)
  rw [Nat.succ_mul] at hWidth
  refine ⟨i,by dsimp only [i]; omega,by dsimp only [i]; omega,?_⟩
  apply congrArg (cycleOrder base s)
  apply Fin.ext
  have hEq : first.val*(h*3)+i = w.val*(h*3)+p.val := by
    dsimp only [i]
    rw [← Nat.add_assoc,← Nat.add_mul,show first.val+(w.val-first.val) = w.val by omega]
  have hBound := Nat.mul_le_mul_right (h*3) (Nat.succ_le_of_lt w.isLt)
  rw [Nat.succ_mul] at hBound
  change (first.val*(h*3)+i)%(f*(h*3)) = p.val+(h*3)*w.val
  rw [hEq,Nat.mod_eq_of_lt (by omega)]
  ac_rfl

/-- The first fine interval in a coarse palette block. -/
def coarseIntervalStart {f : ℕ} (hf : 0 < f) (hSeven : 7 ∣ f) (g : Fin 7) : Fin f :=
  ⟨g.val*(f/7),by
    have hWidth : 7*(f/7) = f := Nat.mul_div_cancel' hSeven
    have hPositive : 0 < f/7 := by omega
    exact (Nat.mul_lt_mul_of_pos_right g.isLt hPositive).trans_eq hWidth⟩

/-- The grouping used for the sampled coarse palettes is precisely
the grouping by successive traversals in the expanded cycle. -/
theorem cycleOrder_interior_of_coarse_label {h f : ℕ}
    (hh : 0 < h) (hf : 0 < f) (hSeven : 7 ∣ f) (base : Fin h ≃ I) (s : I ≃ I)
    (g : Fin 7) (b : Copy (Fin f) I) (hGroup : b.1.val/(f/7) = g.val)
    (hInterior : ¬ boundary (base ⟨0,hh⟩) b) :
    ∃ i, 0 < i ∧ i < (f/7)*(h*3) ∧
      cycleOrder base s (canonicalSpecialPosition hf (by omega : 0 < h*3)
        (coarseIntervalStart hf hSeven g) i) = b := by
  have hWidth : 7*(f/7) = f := Nat.mul_div_cancel' hSeven
  have hPositive : 0 < f/7 := by omega
  have hRem := Nat.mod_lt b.1.val hPositive
  have hEq : (coarseIntervalStart hf hSeven g).val+b.1.val%(f/7) = b.1.val := by
    change g.val*(f/7)+b.1.val%(f/7) = b.1.val
    rw [Nat.mul_comm g.val,← hGroup]
    exact Nat.div_add_mod _ _
  exact cycleOrder_interior_of_label_range hh hf base s (coarseIntervalStart hf hSeven g)
    (f/7) b (by omega) (by omega) hInterior

/-- Use the Hamilton order of the actual retained quotient, starting
at the boundary selected by the exterior construction. -/
theorem FixedDensityRecut.exists_anchored_special_interval_order
    {V I : Type*} [Fintype V] [Fintype I]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (start : I) :
    let s := R.order.permCongr (finRotate (Fintype.card I))
    ∃ base : Fin (Fintype.card I) ≃ I,
      (∀ i, i.val = 0 → base i = start) ∧
      (∀ i, base (finRotate (Fintype.card I) i) = s (base i)) ∧
      (∀ i, R.side (s i) = !R.side i) := by
  intro s
  obtain ⟨base,hRoot,hCycle,hPerm⟩ :=
    reroot_hamiltonian_order _ R.order start R.cycle
  have hBase (i : Fin (Fintype.card I)) : base (finRotate _ i) = s (base i) := by
    dsimp only [s]
    rw [← hPerm,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  refine ⟨base,hRoot,hBase,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := base.surjective i
  rw [← hBase]
  exact R.adj_cross _ _ (hCycle j)

/-- The palette label records the physical copy, shore, and product column
of each vertex, even after the transfer and insertion steps. -/
theorem RecutPaletteCells.mem_cell_of_fine_label
    {V I Q J T : Type*} [Fintype I] [Fintype Q] [Fintype J] [Fintype T]
    {f : ℕ} {side : I → Bool} {labels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset V}
    {cells : Copy (Fin f) I → J × T → Finset V}
    (hCells : RecutPaletteCells side labels cells)
    {v : V} {bit : Bool} {l : Q} {w : Fin f} {t : T}
    (hv : v ∈ labels bit (recutLabelIndex Q T f (l,w,t))) :
    ∃ b j, b.1 = w ∧ side b.2.1 = bit ∧ v ∈ cells b (j,t) := by
  obtain ⟨C,hCell,hLabel⟩ := hCells
  rw [← hLabel bit l w t] at hv
  obtain ⟨b,hb,hv⟩ := mem_biUnion.mp hv
  obtain ⟨j,_,hv⟩ := mem_biUnion.mp hv
  obtain ⟨hw,hbit⟩ := (mem_filter.mp hb).2
  refine ⟨b,j,hw,hbit,?_⟩
  rw [hCell b (j,t)]
  exact mem_biUnion.mpr ⟨l,mem_univ _,hv⟩

/-- The palette labels supplied by the recut are supported on
their physical fine interval and shore. -/
theorem RecutPaletteCells.mem_parent_of_fine_label
    {V I Q J T : Type*} [Fintype I] [Fintype Q] [Fintype J] [Fintype T]
    {f : ℕ} {side : I → Bool} {labels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset V}
    {cells : Copy (Fin f) I → J × T → Finset V}
    (hCells : RecutPaletteCells side labels cells)
    (parts : Copy (Fin f) I → Finset V) (hParent : ∀ b u, cells b u ⊆ parts b)
    {v : V} {bit : Bool} {l : Q} {w : Fin f} {t : T}
    (hv : v ∈ labels bit (recutLabelIndex Q T f (l,w,t))) :
    ∃ b, b.1 = w ∧ side b.2.1 = bit ∧ v ∈ parts b := by
  obtain ⟨b,j,hw,hbit,hvCell⟩ := hCells.mem_cell_of_fine_label hv
  exact ⟨b,hw,hbit,hParent b (j,t) hvCell⟩

/-- After removing the sampled forward boundary, membership in
a physical palette block gives a vertex at an interior position of
the corresponding fine or coarse Hamilton interval. -/
theorem RecutPaletteCells.mem_interior_of_palette_block
    {V Y I Q J T : Type*} [Fintype I] [Fintype Q] [Fintype J] [Fintype T]
    {h f : ℕ} (hh : 0 < h) (hf : 0 < f) (hSeven : 7 ∣ f)
    (base : Fin h ≃ I) (s : I ≃ I) (side : I → Bool)
    (labels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset V)
    (cells : Copy (Fin f) I → J × T → Finset V)
    (hCells : RecutPaletteCells side labels cells)
    (parts : Copy (Fin f) I → Finset V) (hParent : ∀ b u, cells b u ⊆ parts b)
    (emb : V ↪ Y) (group : Fin (Fintype.card (Q × Fin f × T)) → Fin 7)
    (hGroup : ∀ l w t, (group (recutLabelIndex Q T f (l,w,t))).val = w.val/(f/7))
    (i : Fin (Fintype.card (Q × Fin f × T)) ⊕ Fin 7) (v : Y) :
    let start := base ⟨0,hh⟩
    let boundarySet := ((univ : Finset (Fin f)).biUnion (fun w => parts (w,start,.forward))).map emb
    let fineBlock l := (labels false l).map emb ∪ (labels true l).map emb
    let block := Sum.elim fineBlock
      (fun g => (univ.filter (fun l => group l = g)).biUnion fineBlock) i
    let first := Sum.elim (fun l => ((recutLabelIndex Q T f).symm l).2.1)
      (coarseIntervalStart hf hSeven) i
    let width := Sum.elim (fun _ => 1) (fun _ => f/7) i
    v ∈ block \ boundarySet →
      ∃ p, 0 < p ∧ p < width*(h*3) ∧
        let b := cycleOrder base s (canonicalSpecialPosition hf (by omega : 0 < h*3) first p)
        v ∈ (parts b).map emb ∧
        match i with
        | .inl l => ∃ j, v ∈ (cells b (j,((recutLabelIndex Q T f).symm l).2.2)).map emb
        | .inr _ => True := by
  intro start boundarySet fineBlock block first width hv
  obtain ⟨hvBlock,hvBoundary⟩ := mem_sdiff.mp hv
  have hFine (l : Q) (w : Fin f) (t : T) (hv' : v ∈ fineBlock (recutLabelIndex Q T f (l,w,t))) :
      ∃ (b : Copy (Fin f) I) (j : J), b.1 = w ∧ ¬ boundary start b ∧
        v ∈ (parts b).map emb ∧ v ∈ (cells b (j,t)).map emb := by
    have hFind : ∃ bit x, x ∈ labels bit (recutLabelIndex Q T f (l,w,t)) ∧ emb x = v := by
      rcases mem_union.mp hv' with hx | hx
      · change v ∈ (labels false (recutLabelIndex Q T f (l,w,t))).map emb at hx
        obtain ⟨x,hx',he⟩ := mem_map.mp hx
        exact ⟨false,x,hx',he⟩
      · change v ∈ (labels true (recutLabelIndex Q T f (l,w,t))).map emb at hx
        obtain ⟨x,hx',he⟩ := mem_map.mp hx
        exact ⟨true,x,hx',he⟩
    obtain ⟨bit,x,hx,rfl⟩ := hFind
    obtain ⟨b,j,hw,_,hxCell⟩ := hCells.mem_cell_of_fine_label hx
    have hxPart := hParent b (j,t) hxCell
    refine ⟨b,j,hw,?_,mem_map.mpr ⟨x,hxPart,rfl⟩,mem_map.mpr ⟨x,hxCell,rfl⟩⟩
    rintro ⟨hi,hj⟩
    have hb : b = (w,start,.forward) := Prod.ext hw (Prod.ext hi hj)
    exact hvBoundary (mem_map.mpr ⟨x,mem_biUnion.mpr ⟨w,mem_univ _,hb ▸ hxPart⟩,rfl⟩)
  cases i with
  | inl l =>
    obtain ⟨⟨tag,w,t⟩,rfl⟩ := (recutLabelIndex Q T f).surjective l
    obtain ⟨b,j,hw,hb,hvPart,hvCell⟩ := hFine tag w t hvBlock
    obtain ⟨p,hp,hpUpper,he⟩ := cycleOrder_interior_of_label_range hh hf base s w 1 b
      (by rw [hw]) (by rw [hw]; omega) hb
    refine ⟨p,hp,hpUpper,?_⟩
    refine ⟨?_,⟨j,?_⟩⟩
    · simpa only [first,Sum.elim_inl,Equiv.symm_apply_apply,he] using hvPart
    · simpa only [first,Sum.elim_inl,Equiv.symm_apply_apply,he] using hvCell
  | inr g =>
    obtain ⟨l,hl,hvFine⟩ := mem_biUnion.mp hvBlock
    have hg := (mem_filter.mp hl).2
    obtain ⟨⟨tag,w,t⟩,rfl⟩ := (recutLabelIndex Q T f).surjective l
    obtain ⟨b,_,hw,hb,hvPart,_⟩ := hFine tag w t hvFine
    have heGroup : b.1.val/(f/7) = g.val := by rw [hw,← hGroup tag w t,hg]
    obtain ⟨p,hp,hpUpper,he⟩ :=
      cycleOrder_interior_of_coarse_label hh hf hSeven base s g b heGroup hb
    refine ⟨p,hp,hpUpper,?_⟩
    exact ⟨by simpa only [first,Sum.elim_inr,he] using hvPart,trivial⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
