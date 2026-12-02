module

public import OverfullWork.ChenShanSharpnessExternal

@[expose] public section

namespace OverfullWork.ChenShan.PetersenSharpness

open Finset SimpleGraph OddCutDeficit
open scoped Classical

private def crossIndex (X Y : Finset Pent) (i j : Pent) : Prop :=
  (i ∈ X ∧ j ∉ Y) ∨ (i ∉ X ∧ j ∈ Y)

private instance decCrossIndex (X Y : Finset Pent) (i j : Pent) : Decidable (crossIndex X Y i j) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def outerLinkIndex : Fin 3 ↪ Pent :=
  ⟨fun i => ⟨i.val+1,by omega⟩,by
    intro i j h
    have h' := congrArg Fin.val h
    change i.val+1 = j.val+1 at h'
    exact Fin.ext (by omega)⟩

private def centerIndex : Fin 4 ↪ Pent :=
  ⟨cliqueCenter,by
    intro i j h
    have h' := congrArg Fin.val h
    change i.val+1 = j.val+1 at h'
    exact Fin.ext (by omega)⟩

private theorem outer_index_start (i : Fin 3) : cliqueCenter (linkLeft i) = outerLinkIndex i := rfl

private theorem outer_index_end (i : Fin 3) : cliqueCenter (linkRight i) = outerLinkIndex i+1 := by
  fin_cases i <;> decide

/-- The virtual edges incident to the deleted Petersen vertex are
charged to the deficits of the two path ends and the unattached center. -/
private theorem missing_edges_le_deficit {k : ℕ} (hk : 3 ≤ k)
    (S : Finset (SharpnessVertex k)) (X Y : Finset Pent)
    (hX : ∀ (i : Fin 4) (v : Fin k), Sum.inl (i,v) ∈ S ↔ cliqueCenter i ∈ X)
    (hY : ∀ w : Pent, Sum.inr w ∈ S ↔ w ∈ Y) :
    (if (1 : Pent) ∈ X then 1 else 0) + (if (4 : Pent) ∈ X then 1 else 0) +
      (if (0 : Pent) ∈ Y then k-2 else 0) ≤ deficitMass (sharpnessGraph k) k S := by
  let u : SharpnessVertex k := .inl (0,⟨0,by omega⟩)
  let v : SharpnessVertex k := .inl (3,⟨1,by omega⟩)
  let w : SharpnessVertex k := .inr 0
  have huv : u ≠ v := by
    intro he
    have h : (0 : Fin 4) = 3 := congrArg Prod.fst (Sum.inl.inj he)
    exact (by decide : (0 : Fin 4) ≠ 3) h
  have huw : u ≠ w := Sum.inl_ne_inr
  have hvw : v ≠ w := Sum.inl_ne_inr
  have hU : (sharpnessGraph k).degree u = k-1 := by
    change (sharpnessGraph k).degree (.inl (0,⟨0,by omega⟩)) = k-1
    rw [sharpness_clique_degree_exact hk,ite_eq_left (Or.inl ⟨rfl,rfl⟩)]
  have hV : (sharpnessGraph k).degree v = k-1 := by
    change (sharpnessGraph k).degree (.inl (3,⟨1,by omega⟩)) = k-1
    rw [sharpness_clique_degree_exact hk,ite_eq_left (Or.inr ⟨rfl,rfl⟩)]
  have hW : (sharpnessGraph k).degree w = 2 := sharpness_center_zero_degree k
  have hD (x : SharpnessVertex k) :
      (if x = u then 1 else 0) + (if x = v then 1 else 0) + (if x = w then k-2 else 0) ≤
        k-(sharpnessGraph k).degree x := by
    by_cases hx : x = u
    · subst x
      simp [huv,huw,hU]
      omega
    by_cases hz : x = v
    · subst x
      simp [huv.symm,hvw,hV]
      omega
    by_cases hy : x = w
    · subst x
      simp [huw.symm,hvw.symm,hW]
    · simp [hx,hz,hy]
  have huS : u ∈ S ↔ (1 : Pent) ∈ X := hX 0 _
  have hvS : v ∈ S ↔ (4 : Pent) ∈ X := hX 3 _
  have hwS : w ∈ S ↔ (0 : Pent) ∈ Y := hY 0
  have hBound := sum_le_sum (s := S) (fun x _ => hD x)
  simpa only [sum_add_distrib,sum_ite_eq',huS,hvS,hwS,deficitMass] using hBound

/-- The Petersen cut consists of the physical crossing edges and the
virtual edges paid for by the deficits. -/
theorem sharpness_whole_clique_cut {k : ℕ} (hk : 3 ≤ k)
    (S : Finset (SharpnessVertex k)) (X Y : Finset Pent) (hZero : 0 ∉ X)
    (hX : ∀ (i : Fin 4) (v : Fin k), Sum.inl (i,v) ∈ S ↔ cliqueCenter i ∈ X)
    (hY : ∀ w : Pent, Sum.inr w ∈ S ↔ w ∈ Y) :
    cycleCut 1 X + cycleCut 2 Y + (k-2)*spokeCut X Y ≤
      cutEdges (sharpnessGraph k) S + deficitMass (sharpnessGraph k) k S := by
  let L := univ.filter (fun i : Fin 3 => crossIndex X X (outerLinkIndex i) (outerLinkIndex i+1))
  let C := univ.filter (fun i : Pent => crossIndex Y Y i (i+2))
  let W := univ.filter (fun i : Fin 4 => crossIndex X Y (centerIndex i) (centerIndex i))
  let T : Finset (ExternalIndex k) := L.disjSum (C.disjSum (W ×ˢ univ))
  have hCross : T.card ≤ cutEdges (sharpnessGraph k) S := by
    apply external_occurrences_le_cut hk S T
    intro a ha
    rcases a with i | (w | ⟨i,j⟩)
    · have h : crossIndex X X (outerLinkIndex i) (outerLinkIndex i+1) := by
        simpa only [T,inl_mem_disjSum,L,mem_filter,mem_univ,true_and] using ha
      simpa only [externalEnds,hX,outer_index_start,outer_index_end,crossIndex] using h
    · have h : crossIndex Y Y w (w+2) := by
        simpa only [T,inr_mem_disjSum,inl_mem_disjSum,C,mem_filter,mem_univ,true_and] using ha
      simpa only [externalEnds,hY,crossIndex] using h
    · have h : crossIndex X Y (centerIndex i) (centerIndex i) := by
        simpa only [T,inr_mem_disjSum,mem_product,W,mem_filter,mem_univ,true_and,and_true] using ha
      change crossIndex X Y (cliqueCenter i) (cliqueCenter i) at h
      simpa only [externalEnds,hX,hY,crossIndex] using h
  have hT : T.card = L.card+C.card+(k-2)*W.card := by
    simp [T,card_disjSum,card_product,Nat.add_assoc,Nat.mul_comm]
  have hUnivOuter : (univ : Finset Pent) = univ.map outerLinkIndex ∪ {0,4} := by decide
  have hDisOuter : Disjoint ((univ : Finset (Fin 3)).map outerLinkIndex) {0,4} := by decide
  have hOuter : cycleCut 1 X = L.card + (if (1 : Pent) ∈ X then 1 else 0) + (if (4 : Pent) ∈ X then 1 else 0) := by
    change ((univ : Finset Pent).filter (fun i => crossIndex X X i (i+1))).card = _
    rw [hUnivOuter,filter_union,card_union_of_disjoint (hDisOuter.mono (filter_subset _ _) (filter_subset _ _))]
    rw [filter_map,card_map]
    change L.card + (({0,4} : Finset Pent).filter (fun i => crossIndex X X i (i+1))).card = _
    rw [card_filter _ ({0,4} : Finset Pent), sum_insert (by decide : (0:Pent) ∉ ({4} : Finset Pent)),sum_singleton]
    have h04 : (0:Pent)+1 = 1 := by decide
    have h40 : (4:Pent)+1 = 0 := by decide
    rw [h04,h40]
    simp only [crossIndex,hZero,false_and,not_false_eq_true,true_and,and_true,and_false,false_or,or_false]
    omega
  have hInner : cycleCut 2 Y = C.card := rfl
  have hUnivSpoke : (univ : Finset Pent) = univ.map centerIndex ∪ {0} := by decide
  have hDisSpoke : Disjoint ((univ : Finset (Fin 4)).map centerIndex) {0} := by decide
  have hSpoke : spokeCut X Y = W.card + if (0 : Pent) ∈ Y then 1 else 0 := by
    have he : (X \ Y) ∪ (Y \ X) = (univ : Finset Pent).filter (fun i => crossIndex X Y i i) := by
      ext i
      simp only [mem_union,mem_sdiff]
      constructor
      · intro h
        exact mem_filter.mpr ⟨mem_univ _,h.imp_right And.symm⟩
      · intro h
        exact (mem_filter.mp h).2.imp_right And.symm
    unfold spokeCut
    rw [he,hUnivSpoke,filter_union,card_union_of_disjoint (hDisSpoke.mono (filter_subset _ _) (filter_subset _ _)),
      filter_map,card_map]
    change W.card + (({0} : Finset Pent).filter (fun i => crossIndex X Y i i)).card = _
    rw [card_filter _ ({0} : Finset Pent),sum_singleton]
    simp [crossIndex,hZero]
  have hMissing := missing_edges_le_deficit hk S X Y hX hY
  rw [hT] at hCross
  rw [hOuter,hInner,hSpoke,Nat.mul_add]
  by_cases hz : (0 : Pent) ∈ Y <;> simp only [hz,ite_true,ite_false,Nat.mul_one,Nat.mul_zero] at hMissing ⊢ <;> omega

/-- Proposition 6.1 has no overfull set. A split clique gives a large
physical cut. A union of whole cliques gives an odd Petersen cut. -/
theorem sharpnessGraph_no_overfull {k : ℕ} (hk : 3 ≤ k) (hOddK : Odd k) :
    ¬ (sharpnessGraph k).HasOverfullSubgraph := by
  apply (no_overfull_iff_odd_cut_deficit _).mpr
  intro S hOddS
  rw [sharpnessGraph_maxDegree hk]
  by_cases hWhole : ∀ i : Fin 4, (∀ v : Fin k, Sum.inl (i,v) ∈ S) ∨
       (∀ v : Fin k, Sum.inl (i,v) ∉ S)
  · obtain ⟨X,Y,hZero,hParity,hX,hY⟩ := sharpness_whole_clique_trace hOddK S hOddS hWhole
    exact (thickened_petersen_odd_cut k hk X Y hParity).trans
      (sharpness_whole_clique_cut hk S X Y hZero hX hY)
  · push_neg at hWhole
    obtain ⟨i,⟨v,hv⟩,⟨w,hw⟩⟩ := hWhole
    let T := (univ : Finset (Fin k)).filter (fun v => Sum.inl (i,v) ∈ S)
    have hvT : v ∉ T := fun he => hv (mem_filter.mp he).2
    have hwT : w ∈ T := mem_filter.mpr ⟨mem_univ _,hw⟩
    have hT : 0 < T.card ∧ T.card < k := by
      refine ⟨card_pos.mpr ⟨w,hwT⟩,?_⟩
      simpa only [card_univ,Fintype.card_fin] using
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ T,fun he => hvT (he.symm ▸ mem_univ v)⟩)
    have hDeg (v : SharpnessVertex k) : (sharpnessGraph k).degree v ≤ k :=
      ((sharpnessGraph k).degree_le_maxDegree v).trans_eq (sharpnessGraph_maxDegree hk)
    exact (odd_internal_bound_iff_cut_deficit _ k hDeg S hOddS).mp
      (sharpness_partial_clique_not_overfull hk hOddK S hOddS i hT)

end OverfullWork.ChenShan.PetersenSharpness
