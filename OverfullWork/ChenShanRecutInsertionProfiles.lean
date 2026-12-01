module

public import OverfullWork.ChenShanSampledAnchoredRecut
public import OverfullWork.ChenShanInsertionBatch
public import OverfullWork.ChenShanReducedTransferInputs
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedClusterQuotient DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

/-- Every vertex of the original core has many neighbors in the
retained opposite base clusters. This includes vertices subsequently
discarded from the cleaned cells, and the bound is uniform in the
actual reduced order. -/
theorem FixedDensityRecut.insertion_profile_mass
    {V I : Type*} [Fintype V] [Fintype I]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (hSides : ∀ bit, Fintype.card (Side a bit) = m₀)
    (hCross : ∀ x y, D.Adj x y → a y = !a x)
    (hSym : ∀ x y, D.Adj x y → D.Adj y x)
    (hMin : ∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ))
    (hα : 0 ≤ α) (hθ : 8*θMax ≤ α/4)
    (hRound : ((K*(bOther*(12*K*q*(2*(L+1)))+6*q*(2*(L+1))):ℕ):ℝ) ≤ α*m₀/4)
    (x : V) :
    let n := q*(3*(2*(L+1)))*R.cell
    let P (i : Side R.side (!a x)) := cluster R.retained i.val
    (α/2)*(Fintype.card (Side R.side (!a x)):ℝ)*n ≤
      profileCount (univ.biUnion P) (outProfile D x) := by
  intro n P
  let bit := !a x
  let A := (univ : Finset V).filter (fun y => a y = bit)
  let T := (univ : Finset I).filter (fun i => R.side i = bit)
  let B := T.biUnion (cluster R.retained)
  have hUnion : univ.biUnion P = B := by
    ext y
    simp only [P,B,T,mem_biUnion,mem_univ,mem_filter,true_and]
    exact ⟨fun ⟨i,hi⟩ => ⟨i.val,i.property,hi⟩,fun ⟨i,hi,hy⟩ => ⟨⟨i,hi⟩,hy⟩⟩
  obtain ⟨hT,hDis,hCover,hPool⟩ := R.label_parts bit
  change T.card = R.h at hT
  change Disjoint (R.pool bit) B at hDis
  change R.pool bit ∪ B = A \ R.del bit at hCover
  have hB : B ⊆ A := by
    have hSub : B ⊆ R.pool bit ∪ B := subset_union_right
    rw [hCover] at hSub
    exact hSub.trans sdiff_subset
  have hA : A.card = m₀ := by
    let equiv : ↥A ≃ Side a bit := Equiv.subtypeEquivRight (by intro y; simp [A])
    exact (Fintype.card_coe A).symm.trans ((Fintype.card_congr equiv).trans (hSides bit))
  have hN : B.card = T.card*n := by
    change (T.biUnion (cluster R.retained)).card = _
    rw [card_biUnion (fun i _ j _ hij => clusters_disjoint R.retained hij)]
    simp only [R.recut_size, n, sum_const,Nat.nsmul_eq_mul]
  have hLoss : (A \ B).card = R.extra+(R.del bit).card := by
    have h₁ := card_sdiff_add_card_eq_card hB
    have hDel : R.del bit ⊆ A := (R.deleted bit).1
    have h₂ := card_sdiff_add_card_eq_card hDel
    rw [← hCover,card_union_of_disjoint hDis,hPool] at h₂
    omega
  have hh : R.h ≤ K := by
    have h := side_card_add R.side
    rw [R.side_card false,R.side_card true] at h
    have hK := R.cluster_upper
    omega
  have hTrim : R.h*(R.oldSize-n) ≤ K*(bOther*(12*K*q*(2*(L+1)))+6*q*(2*(L+1))) := by
    apply Nat.mul_le_mul hh
    exact R.rounding_loss.le.trans (by gcongr)
  have hLossR : ((A \ B).card:ℝ) ≤ α*m₀/2 := by
    have hTmp := (show (↑(R.h*(R.oldSize-n)):ℝ) ≤
      ↑(K*(bOther*(12*K*q*(2*(L+1)))+6*q*(2*(L+1)))) by exact_mod_cast hTrim).trans hRound
    have hExc := (R.old_exception bit).trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _))
    rw [hLoss,R.exception_mass bit,Nat.cast_add]
    exact (add_le_add hExc hTmp).trans_eq (by ring)
  have hProfileSub : outProfile D x ⊆ A := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,hCross x y (mem_filter.mp hy).2⟩
  have hProfileCard : (outProfile D x).card = inDegree D x := by
    unfold outProfile inDegree inNeighbours
    congr 1
    ext y
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨hSym _ _,hSym _ _⟩
  have hCount : (outProfile D x).card ≤ (B ∩ outProfile D x).card+(A \ B).card := by
    refine (card_le_card (show outProfile D x ⊆ (B ∩ outProfile D x) ∪ (A \ B) from ?_)).trans
      (card_union_le _ _)
    intro y hy
    by_cases hyB : y ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨hyB,hy⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hProfileSub hy,hyB⟩)
  have hCountR : ((outProfile D x).card:ℝ) ≤
      ((B ∩ outProfile D x).card:ℝ)+((A \ B).card:ℝ) := by exact_mod_cast hCount
  have hMass : (α/2)*(m₀:ℝ) ≤ profileCount B (outProfile D x) := by
    rw [hProfileCard] at hCountR
    unfold profileCount
    linarith only [hCountR,hLossR,hMin x]
  rw [hUnion, R.side_card]
  have hSize : ((R.h:ℝ)*n) ≤ m₀ := by
    exact_mod_cast (show R.h*n ≤ m₀ by rw [← hT,← hN,← hA]; exact card_le_card hB)
  calc
    _ = (α/2)*((R.h:ℝ)*n) := mul_assoc _ _ _
    _ ≤ (α/2)*m₀ := mul_le_mul_of_nonneg_left hSize (by positivity)
    _ ≤ _ := hMass

/-- The placements and load cap for every label, interval and block. -/
abbrev RecutInsertionPlacements
    {V I Labels T : Type*} [Fintype I] [Fintype Labels] [Fintype T]
    {f visits : ℕ} [Fintype V] (D : Digraph V) (p : I → Bool) (s : Equiv.Perm I)
    (labels : Bool → Fin (Fintype.card (Labels × Fin f × T)) → Finset V)
    (C : Copy (Fin f) I → Labels × (Fin visits × T) → Finset V)
    (θ μ δ : ℝ) (h : ℕ) : Prop :=
  ∀ bit l i t (avoid : Side p bit),
    let label := labels bit (recutLabelIndex Labels T f (l,i,t))
    let retained := ((univ : Finset I).filter (fun a => p a = bit)).biUnion
      (fun a => (univ : Finset (ExpandedCycleVisit × Fin visits)).biUnion
        (fun z => C (i,a,z.1) (l,z.2,t)))
    let pool := label \ retained
    ∃ place : pool → Side p bit,
      (∀ x, place x ≠ avoid ∧
        ∀ b z, b.2.1 = s (place x).val →
          μ*(C b z).card ≤ profileCount (C b z) (outProfile D x.val)) ∧
      (∀ j, ((univ : Finset pool).filter (fun x => place x = j)).card ≤
        ⌈4*(pool.card:ℝ)/((δ-θ)*h)⌉₊ + 1) ∧
      (∑ j, ((univ : Finset pool).filter (fun x => place x = j)).card) = pool.card

/-- Place every vertex of an actual insertion pool in a tested
successor-visit cluster, with a rounded load cap and a protected
cluster. The chosen destinations pass all product-cell profile tests. -/
theorem recut_capped_insertions
    {V I Labels T : Type*} [Fintype V] [Fintype I] [Fintype Labels] [Fintype T]
    {f visits : ℕ}
    (D : Digraph V) (vertexSide : V → Bool) (p : I → Bool) (s : Equiv.Perm I)
    (hSwap : ∀ j, p (s j) = !p j)
    (base : I → Finset V) (shore : Bool → Finset V)
    (labels : Bool → Fin (Fintype.card (Labels × Fin f × T)) → Finset V)
    (C : Copy (Fin f) I → Labels × (Fin visits × T) → Finset V)
    (θ μ δ : ℝ) (n h : ℕ) (hGap : 2 ≤ (δ-θ)*(h:ℝ))
    (hSide : ∀ bit x, x ∈ shore bit → vertexSide x = bit)
    (hCover : ∀ bit, univ.biUnion (labels bit) = shore bit)
    (hMany : ∀ x : V, (δ-θ)*(h:ℝ) ≤
      (((univ : Finset (Side p (!vertexSide x))).filter (fun i =>
        θ*n ≤ profileCount (base i.val) (outProfile D x) ∧
        ∀ b z, b.2.1 = i.val → μ*(C b z).card ≤ profileCount (C b z) (outProfile D x))).card:ℝ)) :
    RecutInsertionPlacements D p s labels C θ μ δ h := by
  intro bit l i t avoid label retained pool
  let opposite : Side p bit ≃ Side p (!bit) := {
    toFun j := ⟨s j.val, by rw [hSwap,j.property]⟩
    invFun j := ⟨s.symm j.val, by
      have hs := hSwap (s.symm j.val)
      rw [s.apply_symm_apply,j.property] at hs
      simpa only [Bool.not_not] using (congrArg Bool.not hs).symm⟩
    left_inv j := Subtype.ext (s.symm_apply_apply j.val)
    right_inv j := Subtype.ext (s.apply_symm_apply j.val) }
  let good (x : pool) : Finset (Side p (!bit)) :=
    univ.filter (fun i => θ*n ≤ profileCount (base i.val) (outProfile D x.val) ∧
      ∀ b z, b.2.1 = i.val → μ*(C b z).card ≤ profileCount (C b z) (outProfile D x.val))
  let eligible (x : pool) : Finset (Side p bit) := (good x).map opposite.symm.toEmbedding
  have hEnough (x : pool) : (δ-θ)*(h:ℝ) ≤ ((eligible x).card:ℝ) := by
    have hx : x.val ∈ shore bit := by
      rw [← hCover]
      exact mem_biUnion.mpr ⟨_,mem_univ _,(mem_sdiff.mp x.property).1⟩
    have hbit := hSide bit x.val hx
    have hm := hMany x.val
    rw [hbit] at hm
    change (δ-θ)*(h:ℝ) ≤ (((good x).map opposite.symm.toEmbedding).card:ℝ)
    simpa only [card_map] using hm
  obtain ⟨place,hPlace,hCap⟩ :=
    chenShan_designated_placement_capacity eligible avoid ((δ-θ)*(h:ℝ)) hGap hEnough
  refine ⟨place,?_,?_,?_⟩
  · intro x
    obtain ⟨hGood,hAvoid⟩ := hPlace x
    obtain ⟨j,hj,hEq⟩ := mem_map.mp hGood
    have hs : s (place x).val = j.val :=
      congrArg Subtype.val ((congrArg opposite hEq).symm.trans (opposite.apply_symm_apply j))
    exact ⟨hAvoid,fun b z hb => (mem_filter.mp hj).2.2 b z (hb.trans hs)⟩
  · intro j
    have hRound : ⌈4*(Fintype.card pool:ℝ)/((δ-θ)*h)⌉₊ + 1 =
        ⌈4*(pool.card:ℝ)/((δ-θ)*h)⌉₊ + 1 := by rw [Fintype.card_coe]
    rw [← hRound]
    convert hCap j using 1
    congr 1
    ext x
    simp
  · rw [sum_card_fiberwise_eq_card_filter univ univ place]
    simp

/-- Each eligible opposite cluster passes the profile test in every
cleaned copy and every cell of that cluster. The same cleaned cells
retain their original insertion pools and walk properties. -/
theorem FixedDensityRecut.anchored_with_eligible_insertion_profiles
    {V I Labels T : Type*} [Fintype V] [Fintype I] [Fintype Labels] [Fintype T]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f
      (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (start : I) (κ tol profileError θ μ : ℝ)
    (hSides : ∀ bit, Fintype.card (Side a bit) = m₀)
    (hCross : ∀ x y, D.Adj x y → a y = !a x)
    (hSym : ∀ x y, D.Adj x y → D.Adj y x)
    (hMin : ∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ))
    (hα : 0 ≤ α) (hθMax : 8*θMax ≤ α/4)
    (hε : profileError ≤ min 1 θ) (hθ : 0 ≤ θ) (hμ : 0 ≤ μ)
    (hMargin : μ+tol ≤ (1-profileError)*θ)
    (hGap : 2 ≤ (α/2-θ)*(R.h:ℝ)) :
    let q := Fintype.card (Labels × Fin f × T)
    let slots := q*(3*(2*(L+1)))
    let n := slots*R.cell
    let profiles := outProfile D
    ((K*(bOther*(12*K*q*(2*(L+1)))+6*q*(2*(L+1))):ℕ):ℝ) ≤ α*m₀/4 →
    0 < q →
    ∀ (O : I → Fin q × (ExpandedCycleVisit × Fin (2*(L+1))) → Finset V)
      (El labels : Bool → Fin q → Finset V),
      let pools := RecutInsertionPools R.side R.cell R.h (R.m/(3*R.h*q)) labels
      AnchoredRecutWithLabels (L := L) (Label := Labels) (Block := T)
        (quotient R.pure R.retained) R.side R.order start D R.shore (cluster R.retained)
        profiles O El labels R.cell R.extra R.h κ tol profileError pools →
      AnchoredRecutWithLabels (L := L) (Label := Labels) (Block := T)
        (quotient R.pure R.retained) R.side R.order start D R.shore (cluster R.retained)
        profiles O El labels R.cell R.extra R.h κ tol profileError (fun C lost =>
          pools C lost ∧
          (∀ x : V, (α/2-θ)*(R.h:ℝ) ≤
            (((univ : Finset (Side R.side (!a x))).filter (fun i =>
              θ*n ≤ profileCount (cluster R.retained i.val) (profiles x) ∧
              ∀ b z, b.2.1 = i.val → μ*(C b z).card ≤ profileCount (C b z) (profiles x))).card:ℝ)) ∧
          RecutInsertionPlacements D R.side (R.order.permCongr (finRotate (Fintype.card I)))
            labels C θ μ (α/2) R.h) := by
  intro q slots n profiles hRound hq O El labels pools hClean
  obtain ⟨g,tail,w,hCycle,hSide,hBip,hLoop,hSame,hNext,hReq,hRoute,
    C,lost,hCell,hDis,hIn,hCover,hLabelDis,hExceptional,hSize,hLost,hPos,hLoss,hSub,hSep,hSuper,hPools⟩ :=
    hClean
  have hEligible : ∀ x : V, (α/2-θ)*(R.h:ℝ) ≤
      (((univ : Finset (Side R.side (!a x))).filter (fun i =>
        θ*n ≤ profileCount (cluster R.retained i.val) (profiles x) ∧
        ∀ b z, b.2.1 = i.val → μ*(C b z).card ≤ profileCount (C b z) (profiles x))).card:ℝ) := by
    intro x
    let P (i : Side R.side (!a x)) := cluster R.retained i.val
    have hSlots : 0 < slots := by dsimp only [slots]; positivity
    have hn : 0 < n := Nat.mul_pos hSlots (by omega)
    have hN (i : Side R.side (!a x)) : (P i).card = n := R.recut_size i.val
    have hDisP : Pairwise (fun i j => Disjoint (P i) (P j)) :=
      fun i j hij => clusters_disjoint R.retained (fun he => hij (Subtype.ext he))
    have hMass := R.insertion_profile_mass hSides hCross hSym hMin hα hθMax hRound x
    have hMany := many_clusters_with_large_profile P hDisP (profiles x) n hn hN hθ hMass
    rw [R.side_card] at hMany
    apply hMany.trans
    exact_mod_cast card_le_card (show
      univ.filter (fun i => θ*n ≤ profileCount (P i) (profiles x)) ⊆
      univ.filter (fun i => θ*n ≤ profileCount (P i) (profiles x) ∧
        ∀ b z, b.2.1 = i.val → μ*(C b z).card ≤ profileCount (C b z) (profiles x)) from by
      intro i hi
      have hLarge := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ _,hLarge,?_⟩
      intro b z hb
      have hOld := hCell b z
      have hTrim := hSub b z
      have hCard : (cluster R.retained b.2.1).card = slots*(recutWalkCell O b z).card := by
        rw [R.recut_size,hOld.1]
      exact insertion_profile_after_cleaning profiles x _ (recutWalkCell O b z) (C b z)
        slots θ profileError tol μ hSlots (hε.trans (min_le_left _ _)) (hε.trans (min_le_right _ _))
        hμ hCard hOld.2.2 (by rw [hb,R.recut_size]; exact hLarge) hTrim.1
        (by rw [hTrim.2.2,hOld.1]; exact hLoss) hMargin)
  refine ⟨g,tail,w,hCycle,hSide,hBip,hLoop,hSame,hNext,hReq,hRoute,
    C,lost,hCell,hDis,hIn,hCover,hLabelDis,hExceptional,hSize,hLost,hPos,hLoss,hSub,hSep,hSuper,hPools,hEligible,?_⟩
  exact recut_capped_insertions D a R.side
    (R.order.permCongr (finRotate (Fintype.card I))) hSide (cluster R.retained) R.shore
    labels C θ μ (α/2) n R.h hGap
    (fun bit x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2) hCover hEligible

/-- Transfer routes on the actual reduced graph for one label and shore. -/
abbrev RecutTransferRoutes
    {V I : Type*} [Fintype V] [Fintype I]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (bit : Bool) (u startCap : ℕ) (added : Side R.side bit → ℕ) : Prop :=
  let s := R.order.permCongr (finRotate (Fintype.card I))
  let G := simpleReducedGraph (quotient R.pure R.retained) R.side R.adj_cross R.adj_symm
  let a₀ := Function.Embedding.subtype (fun i => R.side i = bit)
  let b₀ := a₀.trans s.toEmbedding
  let count := ∑ i, (added i-u)
  let congestion := ⌈3/(ν/4)⌉₊
  ∃ (src : Fin count → Side R.side bit) (dst : Fin count → Side R.side bit × Fin 3)
    (tails : Fin count → List (Side R.side bit)),
    (∀ i, (univ.filter (fun j => src j = i)).card = added i-u) ∧
    (∀ i k, (univ.filter (fun j => dst j = (i,k))).card = if k = 0 then u-added i else u) ∧
    (∀ j, DirectedListRoutes.Route (chenShanTransferGraph G a₀ b₀)
      (src j) (dst j).1 (tails j) ∧ (src j :: tails j).Nodup ∧
      (tails j).length ≤ congestion+3) ∧
    ∀ i, transferDepartureCount src (fun j => (dst j).1) tails
      (fun j => decide ((dst j).2 ≠ 0)) i ≤ 3*congestion*(congestion+3)*u+1+startCap+2*u

/-- Route the exact insertion counts on the recut's loopless transfer
graph. The bounds use the normalized radius, independently of the
actual number of clusters. -/
theorem FixedDensityRecut.route_insertion_counts
    {V I : Type*} [Fintype V] [Fintype I]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (hν : 0 < ν) (hr : 2 ≤ ⌈(ν/4)*(R.h:ℝ)⌉₊)
    (bit : Bool) (u startCap : ℕ) (added : Side R.side bit → ℕ)
    (hTotal : (∑ i, added i) = 3*R.h*u) (hStart : ∀ i, added i-u ≤ startCap) :
    RecutTransferRoutes R bit u startCap added := by
  let s := R.order.permCongr (finRotate (Fintype.card I))
  let G := simpleReducedGraph (quotient R.pure R.retained) R.side R.adj_cross R.adj_symm
  let a₀ := Function.Embedding.subtype (fun i => R.side i = bit)
  let b₀ := a₀.trans s.toEmbedding
  let congestion := ⌈3/(ν/4)⌉₊
  let r := ⌈(ν/4)*(R.h:ℝ)⌉₊
  let t := ⌈(2*τ)*(R.h:ℝ)⌉₊
  have hCycle (j : I) : (quotient R.pure R.retained).Adj j (s j) := by
    obtain ⟨i,rfl⟩ := R.order.surjective j
    simpa only [s,Equiv.permCongr_apply,Equiv.symm_apply_apply] using R.cycle i
  obtain ⟨_,_,_,_,_,hExpand,hOut,_⟩ := R.reduced
  obtain ⟨hRob,hDegrees,hIndeg,hPos,hForbidden,hCongestion,hLength⟩ :=
    reduced_graph_transfer_inputs (quotient R.pure R.retained) R.side R.adj_cross R.adj_symm
      s hCycle R.h r t (ν/4) (by positivity) hr (Nat.le_ceil _) hExpand hOut
  have hSize : Fintype.card (Side R.side bit) = R.h := R.side_card bit
  obtain ⟨src,dst,tails,hSrc,hDst,hPaths,hCap⟩ :=
    exists_chenShan_three_cell_reduced_schedule G a₀ b₀ (r-1) (r/2) t (r/2-1)
      u congestion startCap (hRob bit) hPos hForbidden
      (fun j => hDegrees bit _ (mem_map.mpr ⟨j,mem_univ _,rfl⟩))
      (fun j => hIndeg bit _ (mem_map.mpr ⟨j,mem_univ _,rfl⟩))
      (by rw [hSize]; exact hCongestion) added (by rwa [hSize]) hStart
  have hBound : Fintype.card (Side R.side bit)/(r/2)+3 ≤ congestion+3 := by
    rwa [hSize]
  refine ⟨src,dst,tails,?_,?_,fun j => ?_,fun i => (hCap i).trans ?_⟩
  · intro i
    convert hSrc i using 1
    congr 1
    ext j
    simp
  · intro i k
    convert hDst i k using 1
    congr 1
    ext j
    simp
  · obtain ⟨hRoute,hSimple,hCost⟩ := hPaths j
    exact ⟨hRoute,hSimple,hCost.trans hBound⟩
  · gcongr

/-- Route the actual tested placements using their insertion fibers,
with the common growth and rounded cap supplied by the cleaned core. -/
theorem FixedDensityRecut.route_tested_placements
    {V I Labels T : Type*} [Fintype V] [Fintype I] [Fintype Labels] [Fintype T]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f
      (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (hν : 0 < ν) (hr : 2 ≤ ⌈(ν/4)*(R.h:ℝ)⌉₊)
    (θ μ : ℝ) (lost : ℕ) :
    let q := Fintype.card (Labels × Fin f × T)
    let visits := 2*(L+1)
    let s := R.order.permCongr (finRotate (Fintype.card I))
    ∀ (labels : Bool → Fin q → Finset V)
      (C : Copy (Fin f) I → Labels × (Fin visits × T) → Finset V),
      RecutInsertionPools R.side R.cell R.h (R.m/(3*R.h*q)) labels C lost →
      RecutInsertionPlacements D R.side s labels C θ μ (α/2) R.h →
      ∃ growth : ℕ, R.m/(3*R.h*q) = visits*((R.cell-lost)+growth) ∧
        ∀ bit l i t (avoid : Side R.side bit),
          let label := labels bit (recutLabelIndex Labels T f (l,i,t))
          let retained := ((univ : Finset I).filter (fun j => R.side j = bit)).biUnion
            (fun j => (univ : Finset (ExpandedCycleVisit × Fin visits)).biUnion
              (fun z => C (i,j,z.1) (l,z.2,t)))
          let pool := label \ retained
          let cap := ⌈4*(pool.card:ℝ)/((α/2-θ)*R.h)⌉₊ + 1
          ∃ place : pool → Side R.side bit,
            (∀ x, place x ≠ avoid ∧
              ∀ b z, b.2.1 = s (place x).val →
                μ*(C b z).card ≤ profileCount (C b z) (outProfile D x.val)) ∧
            let added (j : Side R.side bit) := ((univ : Finset pool).filter (fun x => place x = j)).card
            (∀ j, added j ≤ cap) ∧ RecutTransferRoutes R bit (visits*growth) cap added := by
  intro q visits s labels C hPools hPlacements
  obtain ⟨growth,hTarget,hQuotas⟩ := hPools
  refine ⟨growth,hTarget,?_⟩
  intro bit l i t avoid label retained pool cap
  obtain ⟨place,hTest,hCap,hCounts⟩ := hPlacements bit l i t avoid
  have hQuota : pool.card = 3*R.h*(visits*growth) := (hQuotas bit l i t).2.2.2
  let added (j : Side R.side bit) := ((univ : Finset pool).filter (fun x => place x = j)).card
  have hStart (j : Side R.side bit) : added j-visits*growth ≤ cap :=
    (Nat.sub_le _ _).trans (hCap j)
  exact ⟨place,hTest,hCap,R.route_insertion_counts hν hr bit (visits*growth) cap
    added (hCounts.trans hQuota) hStart⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
