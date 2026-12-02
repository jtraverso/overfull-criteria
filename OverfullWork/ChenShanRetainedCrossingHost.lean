module

public import OverfullWork.ChenShanFixedDensityAmbientPalettes
public import OverfullWork.ChenShanBalancedCoreDeletion
public import OverfullWork.ChenShanBipartiteRange

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion BipartiteRobustMargin
  KLOS PrunedCore RobustExpansion BiUniversalWalkPadding
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
variable (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]

omit [Fintype W] in
/-- Count the same incidences in the original vertex type and after
embedding its shores in the ambient simple graph. -/
private theorem neighboursIn_map_retained (S : Finset W) (y : W) :
    neighboursIn H (S.map emb) (emb y) =
      inNeighbours (retainedDigraph (H.comap emb)) S y := by
  rw [neighboursIn_eq_filter_card]
  unfold inNeighbours
  rw [← card_map emb (s := S.filter _)]
  congr 1
  ext z
  simp only [mem_filter,mem_map]
  constructor
  · rintro ⟨⟨x,hx,hz⟩,hy⟩
    subst z
    exact ⟨x,⟨hx,hy.symm⟩,rfl⟩
  · rintro ⟨x,⟨hx,hy⟩,hz⟩
    subst z
    exact ⟨⟨x,hx,rfl⟩,(show H.Adj (emb x) (emb y) from hy).symm⟩

/-- Forward extension of the original directed threshold statement to
the physical two shores in the ambient graph. -/
theorem expandsToReal_on_mapped_host_shores (side : W → Bool) (m₀ : ℕ)
    (ν τ : ℝ) (hν : 0 < ν) (hm : 0 < m₀)
    (hSides : ∀ b, Fintype.card (Side side b) = m₀)
    (hCross : ∀ x y, H.Adj (emb x) (emb y) → side y = !side x)
    (hExpand : BipartiteExpandsAt (retainedDigraph (H.comap emb)) side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊)
    (b : Bool) :
    let A (i : Bool) := ((univ : Finset W).filter (fun x => side x = i)).map emb
    ExpandsToReal H (A b) (A (!b)) ν τ := by
  intro A
  let old (i : Bool) := (univ : Finset W).filter (fun x => side x = i)
  let D := retainedDigraph (H.comap emb)
  let r := ⌈ν*(m₀:ℝ)⌉₊
  let t := ⌈τ*(m₀:ℝ)⌉₊
  have hr : 0 < r := Nat.ceil_pos.mpr (mul_pos hν (by exact_mod_cast hm))
  have hCard (i : Bool) : (A i).card = m₀ := by
    change ((old i).map emb).card = m₀
    rw [card_map, ← Fintype.card_subtype]
    exact hSides i
  apply (expandsToReal_iff_integer H _ _ ν τ hν.le).mpr
  rw [hCard b,hCard (!b)]
  intro S hSA hLo hHi
  obtain ⟨T,hT,rfl⟩ := subset_map_iff.mp hSA
  rw [card_map] at hLo hHi ⊢
  have hR := hExpand b T (fun x hx => (mem_filter.mp (hT hx)).2) hLo
    (by simpa only [hSides,hCard] using hHi)
  have hSub : (DirectedRobustExpansion.neighbourhood D r T).map emb ⊆
      BipartiteRobustMargin.neighbours H (A (!b)) r (T.map emb) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    have hyR : r ≤ inNeighbours D T y := (mem_filter.mp hy).2
    have hySide : side y = !b := by
      have hyPos : 0 < inNeighbours D T y := hr.trans_le hyR
      obtain ⟨x,hx⟩ := card_pos.mp hyPos
      obtain ⟨hxT,hxy⟩ := mem_filter.mp hx
      exact (hCross x y hxy).trans (congrArg Bool.not (mem_filter.mp (hT hxT)).2)
    exact mem_filter.mpr ⟨mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hySide⟩,rfl⟩,
      (neighboursIn_map_retained emb H T y).symm ▸ hyR⟩
  exact hR.trans (by simpa only [card_map] using card_le_card hSub)

private theorem expandsAcross_iff_twice_on_equal_shores (A B : Finset V) (ν τ : ℝ)
    (hAB : Disjoint A B) (hSize : A.card = B.card) :
    ExpandsAcross H ν τ A B ↔ ExpandsToReal H A B (2*ν) τ := by
  have hn : ν*((A ∪ B).card:ℝ) = (2*ν)*(B.card:ℝ) := by
    rw [card_union_of_disjoint hAB,hSize,Nat.cast_add]
    ring
  have hN (S : Finset V) :
      (robustNeighbourhoodIn H ν (A ∪ B) S) ∩ B =
        robustNeighbourhoodIn H (2*ν) B S := by
    ext v
    simp only [robustNeighbourhoodIn, mem_inter,mem_filter,mem_union,hn]
    tauto
  constructor <;> intro h S hS hLo hHi
  · simpa only [hn,hN] using h S hS hLo hHi
  · simpa only [hn,hN] using h S hS hLo hHi

private theorem neighboursIn_after_restoring (Y S : Finset V) (hS : Disjoint S Y)
    (v : V) (hv : v ∉ Y) :
    neighboursIn (H \ restoredCoreEdges H Y) S v = neighboursIn H S v := by
  rw [neighboursIn_eq_filter_card,neighboursIn_eq_filter_card]
  congr 1
  ext w
  simp only [mem_filter,sdiff_adj]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · intro h
    refine ⟨h.1,h.2,?_⟩
    intro he
    exact he.2.elim hv (fun hw => disjoint_left.mp hS h.1 hw)

variable {I : Type*} [Fintype I]
variable {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ : ℕ}

private theorem mapped_recut_neighbourhood (S Y : Finset V)
    (A B : Finset V) (hS : S ⊆ A) (hAY : Disjoint A Y) (hBY : Disjoint B Y) (ν₀ : ℝ) :
    robustNeighbourhoodIn (H \ restoredCoreEdges H Y) ν₀ B S =
      robustNeighbourhoodIn H ν₀ B S := by
  ext v
  simp only [robustNeighbourhoodIn,mem_filter]
  constructor
  · intro hv
    exact ⟨hv.1,(neighboursIn_after_restoring H Y S (hAY.mono_left hS) v
      (disjoint_left.mp hBY hv.1)) ▸ hv.2⟩
  · intro hv
    exact ⟨hv.1,(neighboursIn_after_restoring H Y S (hAY.mono_left hS) v
      (disjoint_left.mp hBY hv.1)).symm ▸ hv.2⟩

/-- The original bipartite host retains forward robust expansion and
minimum crossing degree after the balanced recut moves the deleted
vertices' edges into the exterior. -/
theorem FixedDensityRecut.retained_crossing_guarantees
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f q L cellMin bOther m₀)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ < 1/4) (hα : 0 < α)
    (hm : 0 < m₀) (hSides : ∀ b, Fintype.card (Side side b) = m₀)
    (hCross : ∀ x y, H.Adj (emb x) (emb y) → side y = !side x)
    (hExpand : BipartiteExpandsAt (retainedDigraph (H.comap emb)) side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊)
    (hMin : ∀ x, α*(m₀:ℝ) ≤ (inDegree (retainedDigraph (H.comap emb)) x:ℝ))
    (hDelete : ∀ b, ((R.del b).card:ℝ) ≤ (min (ν/2) (α/4))*(m₀:ℝ)) :
    let U (b : Bool) := (R.shore b).map emb
    let G := H \ restoredCoreEdges H ((R.del false ∪ R.del true).map emb)
    ∀ b, ExpandsToReal G (U b) (U (!b)) (ν/2) (2*τ) ∧
      ∀ x ∈ U b, (3*α/4)*(R.m:ℝ) ≤ (neighboursIn G (U (!b)) x:ℝ) := by
  intro U G b
  let old (x : Bool) := (univ : Finset W).filter (fun w => side w = x)
  let A (x : Bool) := (old x).map emb
  let E (x : Bool) := (R.del x).map emb
  let Y := (R.del false ∪ R.del true).map emb
  have hCard (x : Bool) : (A x).card = m₀ := by
    rw [show A x = _ from rfl,card_map,← Fintype.card_subtype]
    exact hSides x
  have hEq (x : Bool) : A x \ E x = U x := by
    change (old x).map emb \ (R.del x).map emb = ((old x) \ R.del x).map emb
    simp only [Finset.map_sdiff]
  have hSep : Disjoint (A b) (A (!b)) := by
    have h := (R.ambient_partition emb).1
    cases b
    · exact h
    · exact h.symm
  have hSub (x : Bool) : E x ⊆ A x := map_subset_map.mpr (R.deleted x).1
  have hDelEq : (E b).card = (E (!b)).card := by
    cases b
    · exact (card_map _).trans (R.deleted_balanced.trans (card_map _).symm)
    · exact (card_map _).trans (R.deleted_balanced.symm.trans (card_map _).symm)
  have hDelν : ((E b).card:ℝ) ≤ (ν/2)*(A b).card := by
    rw [card_map,hCard]
    exact (hDelete b).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hExp := expandsToReal_on_mapped_host_shores emb H side m₀ ν τ hν hm hSides hCross hExpand b
  have hExp' : ExpandsAcross H (ν/2) τ (A b) (A (!b)) :=
    (expandsAcross_iff_twice_on_equal_shores H _ _ _ _ hSep ((hCard b).trans (hCard (!b)).symm)).mpr
      (by simpa only [show 2*(ν/2)=ν by ring] using hExp)
  have hShrink := expandsAcross_after_balanced_vertex_deletion H (A b) (A (!b)) (E b) (E (!b))
    hSep ((hCard b).trans (hCard (!b)).symm) (hSub b) (hSub (!b)) hDelEq
    (by positivity : 0 ≤ ν/2) (by linarith only [hν,hντ]) hτ hDelν hExp'
  rw [hEq b,hEq (!b)] at hShrink
  have hUCard (x : Bool) : (U x).card = R.m := (card_map _).trans (R.shore_card x)
  have hUSep : Disjoint (U b) (U (!b)) := by
    have h := (disjoint_map emb).mpr R.shore_disjoint
    cases b
    · exact h
    · exact h.symm
  have hRetExp : ExpandsToReal H (U b) (U (!b)) (ν/2) (2*τ) := by
    have h := (expandsAcross_iff_twice_on_equal_shores H _ _ _ _ hUSep
      ((hUCard b).trans (hUCard (!b)).symm)).mp hShrink
    simpa only [show 2*(ν/2/2)=ν/2 by ring] using h
  have hY (x : Bool) : Disjoint (U x) Y := by
    change Disjoint ((R.shore x).map emb) Y
    rw [← ((R.ambient_partition emb).2.2.2.2.2 x).1]
    apply Finset.disjoint_left.mpr
    intro v hv
    exact (show v ∈ A x ∧ v ∉ Y from by simpa only [mem_sdiff] using hv).2
  refine ⟨?_,?_⟩
  · intro S hS hLo hHi
    rw [mapped_recut_neighbourhood H S Y (U b) (U (!b)) hS (hY b) (hY (!b))]
    exact hRetExp S hS hLo hHi
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
    have hwSide : side w = b := (mem_filter.mp (mem_sdiff.mp hw).1).2
    have hOriginal : neighboursIn H (A (!b)) (emb w) =
        inDegree (retainedDigraph (H.comap emb)) w := by
      rw [neighboursIn_map_retained]
      unfold inDegree inNeighbours
      congr 1
      ext z
      simp only [old,mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun h => ⟨(hCross w z (show H.Adj (emb z) (emb w) from h).symm).trans
        (congrArg Bool.not hwSide),h⟩⟩
    have hLoss := neighboursIn_after_vertex_deletion H (A (!b)) (E (!b)) (emb w)
    rw [hEq,hOriginal] at hLoss
    have hLossR : (inDegree (retainedDigraph (H.comap emb)) w:ℝ) ≤
        (neighboursIn H (U (!b)) (emb w):ℝ)+(E (!b)).card := by exact_mod_cast hLoss
    have hDelα : ((E (!b)).card:ℝ) ≤ (α/4)*(m₀:ℝ) := by
      rw [card_map]
      exact (hDelete (!b)).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have hMass : (R.m:ℝ) ≤ m₀ := by
      exact_mod_cast (hUCard b).symm.trans_le
        ((card_le_card (show U b ⊆ A b by rw [← hEq]; exact sdiff_subset)).trans_eq (hCard b))
    rw [neighboursIn_after_restoring H Y (U (!b)) (hY (!b)) (emb w)
      (disjoint_left.mp (hY b) (mem_map.mpr ⟨w,hw,rfl⟩))]
    linarith only [hMin w,hLossR,hDelα,mul_le_mul_of_nonneg_left hMass (by positivity : 0 ≤ 3*α/4)]

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
/-- A single size cutoff pays for vertex deletion on both shores
and leaves enough vertices per shore for any prescribed threshold. -/
theorem FixedDensityRecut.retained_crossing_size
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f q L cellMin bOther m₀) (η : ℝ) (hη : 0 < η) (N : ℕ)
    (hSides : ∀ b, Fintype.card (Side side b) = m₀) :
    let B := bOther*(12*K*q*(2*(L+1)))
    max (N+B) ⌈(B:ℝ)/η⌉₊ ≤ m₀ →
      N ≤ R.m ∧ ∀ b, ((R.del b).card:ℝ) ≤ η*(m₀:ℝ) := by
  intro B hCut
  have hH : R.h ≤ K := by
    have h := side_card_add R.side
    rw [R.side_card false,R.side_card true] at h
    exact (show R.h ≤ Fintype.card I by omega).trans R.cluster_upper
  have hDel (b : Bool) : (R.del b).card ≤ B := by
    have h := (R.deleted b).2.le
    exact h.trans (by dsimp [B]; gcongr)
  have hEq : R.m+(R.del false).card = m₀ := by
    have h := card_sdiff_add_card_eq_card (R.deleted false).1
    rw [R.shore_card false,← Fintype.card_subtype,hSides false] at h
    exact h
  have hN := (le_max_left (N+B) _).trans hCut
  have hCap := (Nat.le_ceil ((B:ℝ)/η)).trans
    (show ((⌈(B:ℝ)/η⌉₊:ℕ):ℝ) ≤ m₀ by exact_mod_cast (le_max_right (N+B) _).trans hCut)
  refine ⟨by have := hDel false; omega,fun b => ?_⟩
  exact (by exact_mod_cast hDel b : ((R.del b).card:ℝ) ≤ B).trans
    (by simpa only [mul_comm] using (div_le_iff₀ hη).mp hCap)

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
/-- The graph left after restoring the deleted vertices' edges and
removing any further real edges still crosses the retained shores. -/
theorem FixedDensityRecut.retained_crossing_support
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f q L cellMin bOther m₀) (F : SimpleGraph V) :
    let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
    let U (b : Bool) := (R.shore b).map emb
    let G := (H \ restoredCoreEdges H ((R.del false ∪ R.del true).map emb)) \ F
    ∀ (_hCross : ∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)),
    ∀ x y, G.Adj x y → (x ∈ U false ∧ y ∈ U true) ∨ (x ∈ U true ∧ y ∈ U false) := by
  intro A U G hCross x y hxy
  let Y := (R.del false ∪ R.del true).map emb
  have hAdj : H.Adj x y := hxy.1.1
  have hNot : x ∉ Y ∧ y ∉ Y := by
    constructor
    · exact fun h => hxy.1.2 ⟨hAdj,Or.inl h⟩
    · exact fun h => hxy.1.2 ⟨hAdj,Or.inr h⟩
  have hIn (v : V) (b : Bool) (hv : v ∈ A b) (hn : v ∉ Y) : v ∈ U b := by
    have h := ((R.ambient_partition emb).2.2.2.2.2 b).1
    change v ∈ (R.shore b).map emb
    rw [← h]
    simpa only [mem_sdiff] using And.intro hv hn
  exact (hCross x y hAdj).imp (fun h => ⟨hIn x false h.1 hNot.1,hIn y true h.2 hNot.2⟩)
    (fun h => ⟨hIn x true h.1 hNot.1,hIn y false h.2 hNot.2⟩)

omit [DecidableRel H.Adj] in
/-- Moving the recut edges to the exterior raises the degree of a
retained vertex by at most the number of vertices moved. -/
theorem FixedDensityRecut.restored_exterior_cap
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f q L cellMin bOther m₀)
    (M : MultiGraph V) (a : ℕ)
    (hOld : ∀ b, ∀ x ∈ ((univ : Finset W).filter (fun w => side w = b)).map emb, M.degree x ≤ a) :
    let U := (R.shore false).map emb ∪ (R.shore true).map emb
    let Y := (R.del false ∪ R.del true).map emb
    let N := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))
    U.sup N.degree ≤ a+2*(bOther*(12*K*q*(2*(L+1)))) := by
  intro U Y N
  obtain ⟨_,_,hY,_,_,hParts⟩ := R.ambient_partition emb
  apply Finset.sup_le
  intro v hv
  have hData : M.degree v ≤ a ∧ v ∉ Y := by
    rcases mem_union.mp hv with h | h
    · rw [← (hParts false).1] at h
      have hn : v ∈ ((univ : Finset W).filter (fun w => side w = false)).map emb ∧ v ∉ Y := by
        simpa only [mem_sdiff] using h
      exact ⟨hOld false v hn.1,hn.2⟩
    · rw [← (hParts true).1] at h
      have hn : v ∈ ((univ : Finset W).filter (fun w => side w = true)).map emb ∧ v ∉ Y := by
        simpa only [mem_sdiff] using h
      exact ⟨hOld true v hn.1,hn.2⟩
  have hAdj : (restoredCoreEdges H Y).neighborFinset v ⊆ Y := by
    intro w hw
    have hw' := ((restoredCoreEdges H Y).mem_neighborFinset v w).mp hw
    exact hw'.2.resolve_left hData.2
  have hDegree := card_le_card hAdj
  rw [card_neighborFinset_eq_degree] at hDegree
  change (M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))).degree v ≤ _
  rw [MultiGraph.degree_addCopies,MultiGraph.degree_ofSimpleGraph]
  exact add_le_add hData.1 (hDegree.trans hY)

end OverfullWork.ChenShan.ExpandedCycleVisit
