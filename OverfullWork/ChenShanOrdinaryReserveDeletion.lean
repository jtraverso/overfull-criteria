module

public import OverfullWork.KLOSPartitionRestriction

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Loss of neighbors caused by removing edges is bounded by the
degree in the removed graph. -/
theorem ordinary_neighbour_loss_of_sdiff (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (S : Finset V) (v : V) :
    neighboursIn G S v ≤ neighboursIn H S v + (G \ H).degree v := by
  rw [neighboursIn_eq_filter_card,neighboursIn_eq_filter_card]
  have hCover : S.filter (G.Adj v) ⊆ S.filter (H.Adj v) ∪ (G \ H).neighborFinset v := by
    intro x hx
    obtain ⟨hxS,hxG⟩ := mem_filter.mp hx
    by_cases hxH : H.Adj v x
    · exact mem_union_left _ (mem_filter.mpr ⟨hxS,hxH⟩)
    · exact mem_union_right _ ((mem_neighborFinset _ _ _).mpr ⟨hxG,hxH⟩)
  exact (card_le_card hCover).trans ((card_union_le _ _).trans_eq (by rw [card_neighborFinset_eq_degree]))

/-- The unused ordinary reserve is robust after removing a small set
of vertices and a subgraph of small maximum degree. This supplies the
robustness estimate used before each paired-cut application in
Lemmas 3.22 and 5.13. -/
theorem ordinary_expansion_after_deletion (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (T W : Finset V) (ν τ : ℝ)
    (hWT : W ⊆ T)
    (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτCap : τ ≤ 1/2)
    (hRetain : (T.card:ℝ)/2 ≤ W.card)
    (hVertices : ((T \ W).card:ℝ) ≤ ν*(T.card:ℝ)/2)
    (hEdges : ∀ v, ((G \ H).degree v:ℝ) ≤ ν*(T.card:ℝ)/2)
    (hExpand : ExpandsInside G ν τ T) :
    ExpandsInside H (ν/2) (2*τ) W := by
  intro S hS hLower hUpper
  let n := (T.card:ℝ)
  have hW : (W.card:ℝ) ≤ n := by dsimp [n]; exact_mod_cast card_le_card hWT
  have hLower' : τ*n ≤ (S.card:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hRetain (show 0 ≤ 2*τ by positivity)
    linarith only [h,hLower]
  have hUpper' : (S.card:ℝ) ≤ (1-τ)*n := by
    have h₁ := mul_le_mul_of_nonneg_left hW (show 0 ≤ 1-2*τ by linarith only [hτCap])
    have h₂ := mul_nonneg hτ (show 0 ≤ n from Nat.cast_nonneg _)
    linarith only [hUpper,h₁,h₂]
  let R := robustNeighbourhoodIn G ν T S
  let R' := robustNeighbourhoodIn H (ν/2) W S
  have hGrow : (S.card:ℝ)+ν*n ≤ R.card :=
    hExpand S (hS.trans hWT) hLower' hUpper'
  have hSub : R ∩ W ⊆ R' := by
    intro v hv
    obtain ⟨hvR,hvW⟩ := mem_inter.mp hv
    have hCount : ν*n ≤ (neighboursIn G S v:ℝ) := (mem_filter.mp hvR).2
    have hLoss : (neighboursIn G S v:ℝ) ≤ (neighboursIn H S v:ℝ)+(G \ H).degree v := by
      exact_mod_cast ordinary_neighbour_loss_of_sdiff G H S v
    have hScale := mul_le_mul_of_nonneg_left hW (show 0 ≤ ν/2 by positivity)
    exact mem_filter.mpr ⟨hvW,by linarith only [hCount,hLoss,hEdges v,hScale]⟩
  have hMass : (R.card:ℝ) ≤ (R'.card:ℝ)+((T \ W).card:ℝ) := by
    have h₁ := card_le_card hSub
    have h₂ := card_le_card (show R \ W ⊆ T \ W from fun _ hv =>
      mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1,(mem_sdiff.mp hv).2⟩)
    have h₃ := card_sdiff_add_card_inter R W
    exact_mod_cast (show R.card ≤ R'.card+(T \ W).card by omega)
  have hScale := mul_le_mul_of_nonneg_left hW (show 0 ≤ ν/2 by positivity)
  change (S.card:ℝ)+(ν/2)*(W.card:ℝ) ≤ R'.card
  linarith only [hGrow,hMass,hVertices,hScale]

theorem ordinary_reserve_expands_after_deletion (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (W : Finset V) (ν τ : ℝ)
    (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτCap : τ ≤ 1/2)
    (hRetain : (Fintype.card V:ℝ)/2 ≤ W.card)
    (hVertices : (Wᶜ.card:ℝ) ≤ ν*(Fintype.card V:ℝ)/2)
    (hEdges : ∀ v, ((G \ H).degree v:ℝ) ≤ ν*(Fintype.card V:ℝ)/2)
    (hExpand : ExpandsInside G ν τ univ) :
    ExpandsInside H (ν/2) (2*τ) W := by
  apply ordinary_expansion_after_deletion G H univ W ν τ (subset_univ _) hν hτ hτCap
  · simpa only [card_univ] using hRetain
  · simpa only [card_univ,compl_eq_univ_sdiff] using hVertices
  · simpa only [card_univ] using hEdges
  · exact hExpand

/-- Transfer the reserve estimates to an induced graph on a finite
subset with the given ambient embedding. -/
theorem ordinary_reserve_induced_from_embedding (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (W : Finset V) {X : Type*} [Fintype X] [DecidableEq X]
    (F : SimpleGraph X) [DecidableRel F.Adj] (e : X ↪ V)
    (hImage : (univ : Finset X).map e = W)
    (hAdj : ∀ v w, H.Adj (e v) (e w) ↔ F.Adj v w) (ν τ α : ℝ)
    (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτCap : τ ≤ 1/2) (hαν : 2*ν ≤ α)
    (hRetain : (Fintype.card V:ℝ)/2 ≤ W.card)
    (hVertices : (Wᶜ.card:ℝ) ≤ ν*(Fintype.card V:ℝ)/2)
    (hEdges : ∀ v, ((G \ H).degree v:ℝ) ≤ ν*(Fintype.card V:ℝ)/2)
    (hExpand : ExpandsInside G ν τ univ)
    (hDegree : ∀ v, α*(Fintype.card V:ℝ) ≤ G.degree v) :
    ExpandsInside F (ν/2) (2*τ) univ ∧
      ∀ v, (α/2)*(W.card:ℝ) ≤ F.degree v := by
  constructor
  · apply expandsInside_of_induced_map F H e hAdj
    rw [hImage]
    exact ordinary_reserve_expands_after_deletion G H W ν τ hν hτ hτCap
      hRetain hVertices hEdges hExpand
  · intro v
    have hN := neighboursIn_map_induced F H e hAdj univ v
    rw [hImage, neighboursIn_eq_filter_card F, show (univ.filter (F.Adj v)) = F.neighborFinset v by
      ext x
      rw [mem_filter, mem_neighborFinset]
      exact ⟨And.right, fun hx => ⟨mem_univ _,hx⟩⟩, card_neighborFinset_eq_degree] at hN
    have hStart := degree_add_card_le_neighboursIn_add_order G W (e v)
    have hTotal := card_add_card_compl W
    have hLoss := ordinary_neighbour_loss_of_sdiff G H W (e v)
    have hBound : (G.degree (e v):ℝ) ≤ (F.degree v:ℝ)+(Wᶜ.card:ℝ)+(G \ H).degree (e v) := by
      exact_mod_cast (show G.degree (e v) ≤ F.degree v+Wᶜ.card+(G \ H).degree (e v) by omega)
    have hN₀ := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
    have hα : 0 ≤ α := by linarith only [hν,hαν]
    have hScale := mul_le_mul_of_nonneg_right hαν hN₀
    have hW : (W.card:ℝ) ≤ Fintype.card V := by exact_mod_cast W.card_le_univ
    have hOrder := mul_le_mul_of_nonneg_left hW (show 0 ≤ α/2 by positivity)
    linarith only [hDegree (e v),hBound,hVertices,hEdges (e v),hScale,hOrder]

/-- Prepare the surviving vertex set for a new application of the
paired-cut lemma. The degree and expansion thresholds are normalized
by the order of the surviving induced graph. -/
theorem ordinary_reserve_induce_after_deletion (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (W : Finset V) (ν τ α : ℝ)
    (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτCap : τ ≤ 1/2) (hαν : 2*ν ≤ α)
    (hRetain : (Fintype.card V:ℝ)/2 ≤ W.card)
    (hVertices : (Wᶜ.card:ℝ) ≤ ν*(Fintype.card V:ℝ)/2)
    (hEdges : ∀ v, ((G \ H).degree v:ℝ) ≤ ν*(Fintype.card V:ℝ)/2)
    (hExpand : ExpandsInside G ν τ univ)
    (hDegree : ∀ v, α*(Fintype.card V:ℝ) ≤ G.degree v) :
    let F := H.induce (W : Set V)
    ExpandsInside F (ν/2) (2*τ) univ ∧
      ∀ v, (α/2)*(W.card:ℝ) ≤ F.degree v := by
  intro F
  let e : (W : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hImage : (univ : Finset ↥(W : Set V)).map e = W := by
    ext v
    exact ⟨fun hv => by obtain ⟨x,_,rfl⟩ := mem_map.mp hv; exact x.property,
      fun hv => mem_map.mpr ⟨⟨v,hv⟩, mem_univ _, rfl⟩⟩
  have hAdj (v w : (W : Set V)) : H.Adj (e v) (e w) ↔ F.Adj v w := Iff.rfl
  exact ordinary_reserve_induced_from_embedding G H W F e hImage hAdj ν τ α
    hν hτ hτCap hαν hRetain hVertices hEdges hExpand hDegree

/-- Restrict the reserve to the complement of the current request,
using the same vertex type as the preliminary matching. -/
theorem ordinary_reserve_induce_complement_after_deletion (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (S : Finset V) (ν τ α : ℝ)
    (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτCap : τ ≤ 1/2) (hαν : 2*ν ≤ α)
    (hRetain : (Fintype.card V:ℝ)/2 ≤ Sᶜ.card)
    (hVertices : (S.card:ℝ) ≤ ν*(Fintype.card V:ℝ)/2)
    (hEdges : ∀ v, ((G \ H).degree v:ℝ) ≤ ν*(Fintype.card V:ℝ)/2)
    (hExpand : ExpandsInside G ν τ univ)
    (hDegree : ∀ v, α*(Fintype.card V:ℝ) ≤ G.degree v) :
    let W := (S : Set V)ᶜ
    let F := H.induce W
    letI : DecidableEq ↥W := fun x y => Classical.propDecidable (x = y)
    letI : DecidableRel F.Adj := fun x y => Classical.propDecidable (F.Adj x y)
    ExpandsInside F (ν/2) (2*τ) univ ∧
      ∀ v, (α/2)*(Fintype.card ↥W:ℝ) ≤ F.degree v := by
  intro W F
  let _ : DecidableEq ↥W := fun x y => Classical.propDecidable (x = y)
  let _ : DecidableRel F.Adj := fun x y => Classical.propDecidable (F.Adj x y)
  let e : ↥W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hImage : (univ : Finset ↥W).map e = Sᶜ := by
    ext v
    exact ⟨fun hv => by obtain ⟨x,_,rfl⟩ := mem_map.mp hv; exact mem_compl.mpr x.property,
      fun hv => mem_map.mpr ⟨⟨v,mem_compl.mp hv⟩,mem_univ _,rfl⟩⟩
  have hCard : Fintype.card ↥W = Sᶜ.card := by
    simpa only [card_map,card_univ] using congrArg Finset.card hImage
  obtain ⟨hRobust,hMin⟩ :=
    ordinary_reserve_induced_from_embedding G H Sᶜ F e hImage (fun _ _ => Iff.rfl) ν τ α
      hν hτ hτCap hαν hRetain (by simpa only [compl_compl] using hVertices)
      hEdges hExpand hDegree
  exact ⟨hRobust, fun v => by rw [hCard]; exact hMin v⟩

end OverfullWork.ChenShan
