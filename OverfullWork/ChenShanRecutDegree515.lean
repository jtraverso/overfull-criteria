module

public import OverfullWork.ChenShanRecutSpecialPaths
public import OverfullWork.ChenShanSpecialFactorDegree
public import OverfullWork.ChenShanFinalCoreDegree
public import OverfullWork.ChenShanOrientedPackingRemainder
public import OverfullWork.ChenShanAbsorberFootprint
public import OverfullWork.ChenShanParityCyclesFromHost
public import OverfullWork.ChenShanCrossingPhysicalGraph

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedRobustExpansion BiUniversalWalkPadding
  InducedDigraphSampling DirectedSpanningConfiguration PrunedCore
open scoped Classical

variable {V : Type*} [Fintype V]

private theorem degree_sup_edge_disjoint (P Q : SimpleGraph V)
    (h : Disjoint P.edgeSet Q.edgeSet) (v : V) :
    (P ⊔ Q).degree v = P.degree v + Q.degree v := by
  have hPQ : Disjoint P Q := disjoint_iff_inf_le.mpr fun _ _ hx =>
    Set.disjoint_left.mp h (P.mem_edgeSet.mpr hx.1) (Q.mem_edgeSet.mpr hx.2)
  simp only [← ncard_neighborSet, neighborSet_sup]
  exact Set.ncard_union_eq (disjoint_neighborSet.mpr hPQ v)

variable {W I : Type*} {T : Type} [Fintype W] [Fintype I] [Fintype T]
    {emb : W ↪ V} {H : SimpleGraph V} {M : MultiGraph V}
    {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ : ℕ}
    {R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Unit × Fin f × T)) L cellMin bOther m₀}

local notation "shoreA" => Finset.map emb (R.shore false)
local notation "shoreB" => Finset.map emb (R.shore true)
local notation "restored" => MultiGraph.addCopies M (MultiGraph.ofSimpleGraph
  (restoredCoreEdges H (Finset.map emb (R.del false ∪ R.del true))))

/-- Count the real edges consumed by the two actual systems and the
physical absorber, together with the selected exterior copies. -/
theorem RecutSpecialPathRealization.used_degree {k roundsF roundsC : ℕ} {εFinal d₀ : ℝ}
    (P : RecutSpecialPathRealization (T := T) emb H M R k roundsF roundsC εFinal d₀)
    (F₀ : SimpleGraph V) (hF₀ : F₀ ≤ H)
    (hReserve : F₀.edgeSet ⊆ unorderedReserveEdges (P.reserve 0))
    (v : V) (hv : v ∈ shoreA ∪ shoreB) :
    let F := fromEdgeSet P.finePaths.realEdges ⊔ fromEdgeSet P.coarsePaths.realEdges ⊔ F₀
    F ≤ H ∧
      F.degree v + ∑ i, (paletteCopySubgraph restored (P.selected i)).degree v =
        2*roundsF+2*roundsC+F₀.degree v := by
  intro F
  let F₁ := fromEdgeSet P.finePaths.realEdges
  let F₂ := fromEdgeSet P.coarsePaths.realEdges
  have hEdge₁ : F₁.edgeSet ⊆ P.finePaths.realEdges := by
    change (fromEdgeSet P.finePaths.realEdges).edgeSet ⊆ _
    rw [edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  have hEdge₂ : F₂.edgeSet ⊆ P.coarsePaths.realEdges := by
    change (fromEdgeSet P.coarsePaths.realEdges).edgeSet ⊆ _
    rw [edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  have hH₁ : F₁ ≤ H := fun _ _ h => H.mem_edgeSet.mp (P.paths_in_host (Or.inl (hEdge₁ (F₁.mem_edgeSet.mpr h))))
  have hH₂ : F₂ ≤ H := fun _ _ h => H.mem_edgeSet.mp (P.paths_in_host (Or.inr (hEdge₂ (F₂.mem_edgeSet.mpr h))))
  refine ⟨sup_le (sup_le hH₁ hH₂) hF₀,?_⟩
  have hDis₁ := P.paths_disjoint.mono hEdge₁ hEdge₂
  have hDis₂ : Disjoint (F₁ ⊔ F₂).edgeSet F₀.edgeSet := by
    apply P.absorber_disjoint.mono _ hReserve
    intro e he
    rw [edgeSet_sup] at he
    exact he.elim (fun ha => Or.inl (hEdge₁ ha)) (fun hb => Or.inr (hEdge₂ hb))
  have hf := P.finePaths.real_degree_add_selected v hv hv
  have hc := P.coarsePaths.real_degree_add_selected v hv hv
  change F₁.degree v + _ = _ at hf
  change F₂.degree v + _ = _ at hc
  have hPalette :
      (∑ i, (paletteCopySubgraph restored (P.selected i)).degree v) =
        (∑ c, (P.fine.graph c).degree v)+(∑ c, (P.coarse.graph c).degree v) := by
    rw [Fintype.sum_sum_type]
    congr 1
    · symm
      exact Fintype.sum_equiv
        ((((Fintype.equivFin T).symm).prodCongr (Equiv.refl (Fin f))).trans
          (columnPaletteIndex T f)) _ _ (fun c => congrArg (fun G => G.degree v) (P.fine_graph c))
    · symm
      exact Fintype.sum_equiv
        (Equiv.uniqueProd (Fin 7) (Fin 1))
        _ _ (fun c => congrArg (fun G => G.degree v) (P.coarse_graph c))
  change (F₁ ⊔ F₂ ⊔ F₀).degree v + _ = _
  have h₂ := degree_sup_edge_disjoint (F₁ ⊔ F₂) F₀ hDis₂ v
  have h₁ := degree_sup_edge_disjoint F₁ F₂ hDis₁ v
  simp only [← ncard_neighborSet] at h₂ h₁ hf hc ⊢
  rw [h₂,h₁,hPalette]
  omega

/-- The actual special-factor and absorber deletions are made in the
retained simple graph. The recut edges have already been transferred
to the exterior, so each copy contributes to exactly one side of (5.15). -/
theorem RecutSpecialPathRealization.residual_degree {k roundsF roundsC : ℕ} {εFinal d₀ : ℝ}
    (P : RecutSpecialPathRealization (T := T) emb H M R k roundsF roundsC εFinal d₀)
    (F₀ : SimpleGraph V) (hF₀ : F₀ ≤ H)
    (hReserve : F₀.edgeSet ⊆ unorderedReserveEdges (P.reserve 0))
    (used : ℕ) (hRegular : ∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k)
    (hAbsorber : ∀ v ∈ shoreA ∪ shoreB, 2*roundsF+2*roundsC+F₀.degree v = used) :
    let H' := H \ restoredCoreEdges H (Finset.map emb (R.del false ∪ R.del true))
    let F := fromEdgeSet P.finePaths.realEdges ⊔ fromEdgeSet P.coarsePaths.realEdges ⊔ F₀
    let N := paletteCopySubgraph restored (univ \ univ.biUnion P.selected)
    F ≤ H' ∧ ∀ v ∈ shoreA ∪ shoreB, (H' \ F).degree v + N.degree v = k-used ∧ F.degree v ≤ used := by
  intro H' F N
  let Y := (R.del false ∪ R.del true).map emb
  let G := restoredCoreEdges H Y
  have hG : G ≤ H := fun _ _ h => h.1
  have hRetained (v : V) (hv : v ∈ shoreA ∪ shoreB) : v ∉ Y := by
    have hSides := (R.ambient_partition emb).2.2.2.2.2
    rcases mem_union.mp hv with h | h
    · rw [← (hSides false).1] at h
      exact (mem_sdiff.mp h).2
    · rw [← (hSides true).1] at h
      exact (mem_sdiff.mp h).2
  have hSupport {i : Fin 5} {e : Sym2 V} (he : e ∈ unorderedReserveEdges (P.reserve i)) :
      ∀ v ∈ e, v ∈ shoreA ∪ shoreB := by
    obtain ⟨x,y,hxy,rfl⟩ := he
    have hp := P.reserve_in_core i x y hxy
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hp.1
    · exact hp.2
  have hF : F ≤ H' := by
    intro x y hxy
    have hEdge := F.mem_edgeSet.mpr hxy
    change s(x,y) ∈ ((fromEdgeSet P.finePaths.realEdges ⊔
      fromEdgeSet P.coarsePaths.realEdges) ⊔ F₀).edgeSet at hEdge
    rw [edgeSet_sup,edgeSet_sup,edgeSet_fromEdgeSet,edgeSet_fromEdgeSet] at hEdge
    have hRes : ∃ i, s(x,y) ∈ unorderedReserveEdges (P.reserve i) := by
      rcases hEdge with (h | h) | h
      · rcases P.finePaths.realEdges_subset_reserves h.1 with ha | ha
        · exact ⟨1,ha⟩
        · exact ⟨2,ha⟩
      · rcases P.coarsePaths.realEdges_subset_reserves h.1 with ha | ha
        · exact ⟨3,ha⟩
        · exact ⟨4,ha⟩
      · exact ⟨0,hReserve h⟩
    obtain ⟨i,hi⟩ := hRes
    refine ⟨H.mem_edgeSet.mp (P.reserve_in_host i hi),fun h => ?_⟩
    change H.Adj x y ∧ (x ∈ Y ∨ y ∈ Y) at h
    exact h.2.elim (hRetained x (hSupport hi x (Sym2.mem_mk_left x y)))
      (hRetained y (hSupport hi y (Sym2.mem_mk_right x y)))
  refine ⟨hF,?_⟩
  intro v hv
  have hSplit := MaximumMatching.degree_sdiff_add_of_le H G hG v
  have hK := hRegular v
  rw [MultiGraph.degree_addCopies,MultiGraph.degree_ofSimpleGraph] at hK
  have hRest : (MultiGraph.addCopies restored (MultiGraph.ofSimpleGraph H')).degree v = k := by
    rw [MultiGraph.degree_addCopies,MultiGraph.degree_addCopies,MultiGraph.degree_ofSimpleGraph,
      MultiGraph.degree_ofSimpleGraph]
    change _ + G.degree v + (H \ G).degree v = _
    omega
  have hUse := (P.used_degree F₀ hF₀ hReserve v hv).2
  change F.degree v + _ = _ at hUse
  have hCount := degree_after_removing_selected_and_absorber H' F restored P.selected hF P.selected_disjoint
    k used v hRest (hUse.trans (hAbsorber v hv))
  simpa only [N, ← ncard_neighborSet] using hCount

/-- Equation (5.15) for the physical chord and parity reserves of the
given special paths, under the regularity of the original graph. -/
theorem RecutSpecialPathRealization.residual_degree_515
    {k g : ℕ} {εFinal d₀ ρ ξ : ℝ}
    (rounds : SpecialFactorRounds (Fintype.card (Copy (Fin f) I)) f
      (Fintype.card (Unit × Fin f × T)) (2*(L+1)) g (R.m/(3*R.h*f)) ρ ξ)
    (P : RecutSpecialPathRealization (T := T) emb H M R k rounds.r₃ rounds.rDiamond εFinal d₀)
    (U : Finset V) (hU : U = shoreA ∪ shoreB) (CA : Digraph V) (Q : Digraph ↥U)
    (hCA : CA ≤ P.reserve 0) (hQ : Q ≤ induced (P.reserve 0 \ CA) U)
    (hCAd : ∀ v, inDegree (induced CA U) v = rounds.r₁+rounds.r₂ ∧
      outDegree (induced CA U) v = rounds.r₁+rounds.r₂)
    (hQd : ∀ v, inDegree Q v = 5*rounds.rDiamond ∧ outDegree Q v = 5*rounds.rDiamond)
    (hq : 0 < Fintype.card (Unit × Fin f × T))
    (hRegular : ∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) :
    let F₀ := (hostEdges (H.induce (U : Set V)) (induced CA U ⊔ Q)).map
      (Function.Embedding.subtype (· ∈ U))
    let F := fromEdgeSet P.finePaths.realEdges ⊔ fromEdgeSet P.coarsePaths.realEdges ⊔ F₀
    let H' := H \ restoredCoreEdges H (Finset.map emb (R.del false ∪ R.del true))
    let N := paletteCopySubgraph restored (univ \ univ.biUnion P.selected)
    let s := Fintype.card (Unit × Fin f × T)*rounds.r₃+7*rounds.rDiamond
    F ≤ H' ∧ ∀ v ∈ U, (H' \ F).degree v+N.degree v = k-2*(s-rounds.r) ∧
      F.degree v ≤ 2*(s-rounds.r) := by
  subst U
  intro F₀ F H' N s
  let U := shoreA ∪ shoreB
  have hHost (x y : V) (h : (P.reserve 0).Adj x y) : H.Adj x y :=
    H.mem_edgeSet.mp (P.reserve_in_host 0 ⟨x,y,h,rfl⟩)
  obtain ⟨hF₀,hRes,hDeg⟩ := absorber_physical_graph H (P.reserve 0) CA U Q
    (rounds.r₁+rounds.r₂) (5*rounds.rDiamond) hHost P.absorber_oriented hCA hQ hCAd hQd
  change F₀ ≤ H at hF₀
  change F₀.edgeSet ⊆ _ at hRes
  change ∀ v ∈ U, F₀.degree v = _ at hDeg
  have hBudget : s-rounds.r = rounds.r₁+rounds.r₂+rounds.r₃+6*rounds.rDiamond :=
    (special_rounds_remaining_color_budget (k := 2*s) rounds hq le_rfl).2.1
  have hAbsorb (v : V) (hv : v ∈ U) : 2*rounds.r₃+2*rounds.rDiamond+F₀.degree v = 2*(s-rounds.r) := by
    have h := hDeg v hv
    rw [h,hBudget]
    omega
  have hCount := P.residual_degree F₀ hF₀ hRes (2*(s-rounds.r)) hRegular
    (fun v hv => by simpa only [← ncard_neighborSet] using hAbsorb v hv)
  simpa only [F,H',N, ← ncard_neighborSet] using hCount

/-- Apply (5.15) to the very same marked-cycle witness built on the
sampled recut, using its actual exterior copies and its physical edges. -/
theorem RecutSpecialPathsWithParityCycles.residual_graph {k g : ℕ} {εFinal d₀ ξ : ℝ}
    (param : ChordReserveParameters (d₀/2))
    (hPaths : RecutSpecialPathsWithParityCycles (T := T) emb H M R param εFinal ξ (k := k) (g := g))
    (hq : 0 < Fintype.card (Unit × Fin f × T))
    (hRegular : ∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) :
    let U := shoreA ∪ shoreB
    let H' := H \ restoredCoreEdges H (Finset.map emb (R.del false ∪ R.del true))
    ∃ rounds : SpecialFactorRounds (Fintype.card (Copy (Fin f) I)) f
      (Fintype.card (Unit × Fin f × T)) (2*(L+1)) g (R.m/(3*R.h*f)) param.ρ ξ,
    ∃ P : RecutSpecialPathRealization (T := T) emb H M R k rounds.r₃ rounds.rDiamond εFinal d₀,
    ∃ (Habs CA : Digraph V) (Q : Digraph ↥(Uᶜ)ᶜ),
    let F₀ := (hostEdges (H.induce ((Uᶜ)ᶜ : Finset V)) (induced CA (Uᶜ)ᶜ ⊔ Q)).map
      (Function.Embedding.subtype (· ∈ (Uᶜ)ᶜ))
    let F := fromEdgeSet P.finePaths.realEdges ⊔ fromEdgeSet P.coarsePaths.realEdges ⊔ F₀
    let N := paletteCopySubgraph restored (univ \ univ.biUnion P.selected)
    let s := Fintype.card (Unit × Fin f × T)*rounds.r₃+7*rounds.rDiamond
    Habs ≤ P.reserve 0 ∧ CA ≤ Habs ∧ Q ≤ induced (Habs \ CA) (Uᶜ)ᶜ ∧
    (∀ x y, CA.Adj x y → x ∈ (Uᶜ)ᶜ ∧ y ∈ (Uᶜ)ᶜ) ∧
    RecutAbsorbsRemainder (r := rounds.r)
      (paletteWitnessCastCore (compl_compl U).symm P.finePaths)
      (paletteWitnessCastCore (compl_compl U).symm P.coarsePaths) (P.reserve 0) Habs CA Q ∧
      F ≤ H' ∧ ∀ v ∈ U, (H' \ F).degree v+N.degree v = k-2*(s-rounds.r) ∧
        F.degree v ≤ 2*(s-rounds.r) := by
  intro U H'
  obtain ⟨rounds,P,G,CA,Q,hG,hCA,hQ,hCore,hCAd,hQd,hAbs⟩ := hPaths
  have hQ' : Q ≤ induced (P.reserve 0 \ CA) (Uᶜ)ᶜ := fun _ _ h =>
    ⟨hG (hQ h).1,(hQ h).2⟩
  have hCA' := hCA.trans hG
  have hCount := P.residual_degree_515 rounds ((Uᶜ)ᶜ) (compl_compl U) CA Q
    hCA' hQ' hCAd hQd hq hRegular
  refine ⟨rounds,P,G,CA,Q,hG,hCA,hQ,hCore,hAbs,hCount.1,?_⟩
  intro v hv
  have h := hCount.2 v (by rwa [compl_compl])
  simpa only [← ncard_neighborSet] using h

/-- The deletion bound in (5.15) pays for the loss in forward robust
expansion on the retained shores. Lemma 5.12 then gives the narrower
range required by the fixed-list matching packing. -/
theorem recut_physical_deletion_expands {g : ℕ} {ρ ξ : ℝ}
    (rounds : SpecialFactorRounds (Fintype.card (Copy (Fin f) I)) f
      (Fintype.card (Unit × Fin f × T)) (2*(L+1)) g (R.m/(3*R.h*f)) ρ ξ)
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj] (a b τ₀ p : ℝ)
    (hf : 0 < f) (hq : 0 < Fintype.card (Unit × Fin f × T))
    (ha : 0 < a) (haOne : a ≤ 1) (hb : 0 < b) (hτ : 0 < τ₀) (hp : 0 < p)
    (hτa : τ₀ < a/16) (hRounding : 1 ≤ ρ*((R.m/(3*R.h*f):ℕ):ℝ))
    (hSmall : 60*ρ ≤ (min a b/2)*(Fintype.card (Copy (Fin f) I):ℝ))
    (hForward : ∀ x ∈ shoreA, a*(R.m:ℝ) ≤ (neighboursIn G shoreB x:ℝ))
    (hBackward : ∀ y ∈ shoreB, a*(R.m:ℝ) ≤ (neighboursIn G shoreA y:ℝ))
    (hExpand : ExpandsToReal G shoreA shoreB b τ₀)
    (hDelete : ∀ v ∈ shoreA ∪ shoreB,
      F.degree v ≤ 2*(Fintype.card (Unit × Fin f × T)*rounds.r₃+7*rounds.rDiamond-rounds.r)) :
    let σ := min τ₀ (p*a/200)
    let μ := min (b/2) (a*σ/8)
    0 < μ ∧ μ ≤ σ ∧ σ < p*a/100 ∧
      CrossingExpandsReal (crossingPhysicalEdges (G \ F) shoreA shoreB) μ σ := by
  have hDiv : f ∣ Fintype.card (Unit × Fin f × T) := by
    exact ⟨Fintype.card T,by simp⟩
  have hMass := (R.special_factor_dimensions hf hq hDiv).2.2.2.symm
  have hBudget := special_rounds_used_degree_bound rounds hRounding hMass hSmall
  have hA : (shoreA).card = R.m := (card_map _).trans (R.shore_card false)
  have hB : (shoreB).card = R.m := (card_map _).trans (R.shore_card true)
  refine crossingPhysicalEdges_after_deletion G F shoreA shoreB a b τ₀ p (hA.trans hB.symm)
    ha haOne hb hτ hp hτa (by simpa only [hB] using hForward)
    (by simpa only [hA] using hBackward) hExpand ?_
  intro v hv
  rw [hB]
  apply le_trans _ hBudget
  exact_mod_cast (hDelete v hv).trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))

end OverfullWork.ChenShan.ExpandedCycleVisit
