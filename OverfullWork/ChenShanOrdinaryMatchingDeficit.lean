module

public import OverfullWork.KLOSRobustComponents
public import OverfullWork.ChenShanTutteDeficitAugmentation

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The incidence estimate of Step 2 of Lemma 3.22. The odd
components of the Tutte–Berge certificate charge their incidences
into the deleted set, using the lower degree bound for every
component and the upper degree sum at the deleted vertices. -/
theorem ordinary_matching_deficit_incidence_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (C : Finset (Finset V)) (d b loss : ℝ) (n h : ℕ)
    (hn : Fintype.card V ≤ n) (hb : 0 ≤ b)
    (hDisjoint : (↑C : Set (Finset V)).PairwiseDisjoint id)
    (hOutside : ∀ Y ∈ C, Y ⊆ Xᶜ)
    (hNonempty : ∀ Y ∈ C, Y.Nonempty)
    (hClosed : ∀ Y ∈ C, ∀ v ∈ Y, ∀ w ∉ X, G.Adj v w → w ∈ Y)
    (hLower : ∀ v, d-b ≤ (G.degree v:ℝ))
    (hUpper : (incidences G Xᶜ X:ℝ) ≤ (d+b)*(X.card:ℝ)+loss)
    (hDeficit : C.card = X.card+h) :
    (d-b+1)*(h:ℝ) ≤ n+2*b*n+loss := by
  have hEach (Y : Finset V) (hY : Y ∈ C) :
      d-b+1-(Y.card:ℝ) ≤ (incidences G Y X:ℝ) := by
    obtain ⟨v,hv⟩ := hNonempty Y hY
    have hSub : (Xᶜ.filter (G.Adj v)) ⊆ Y.erase v := by
      intro w hw
      obtain ⟨hwX,hwG⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨hwG.ne.symm,hClosed Y hY v hv w (mem_compl.mp hwX) hwG⟩
    have hInside : (neighboursIn G Xᶜ v:ℝ)+1 ≤ Y.card := by
      rw [neighboursIn_eq_filter_card]
      exact_mod_cast (Nat.add_le_add_right (card_le_card hSub) 1 |>.trans_eq (card_erase_add_one hv))
    have hCharge : (neighboursIn G X v:ℝ) ≤ (incidences G X Y:ℝ) := by
      unfold incidences
      exact_mod_cast single_le_sum (fun w _ => Nat.zero_le (neighboursIn G X w)) hv
    have hTotal : (neighboursIn G X v:ℝ)+(neighboursIn G Xᶜ v:ℝ) = (G.degree v:ℝ) := by
      exact_mod_cast LowSetEdgePreprocessing.neighboursIn_add_compl G X v
    rw [incidences_comm]
    linarith only [hInside,hCharge,hTotal,hLower v]
  have hCount : (∑ Y ∈ C, (Y.card:ℝ)) + X.card ≤ n := by
    have hUnion : C.biUnion id ⊆ Xᶜ := by
      intro v hv
      obtain ⟨Y,hY,hvY⟩ := mem_biUnion.mp hv
      exact hOutside Y hY hvY
    have hSum : (C.biUnion id).card = ∑ Y ∈ C, Y.card :=
      card_biUnion (fun Y hY Z hZ hNe => hDisjoint hY hZ hNe)
    have hAll := card_le_card hUnion
    have hComp := card_compl_add_card X
    rw [hSum] at hAll
    exact_mod_cast (show (∑ Y ∈ C, Y.card)+X.card ≤ n by omega)
  have hUnion : ∑ Y ∈ C, (incidences G Y X:ℝ) ≤ (incidences G Xᶜ X:ℝ) := by
    have hCover : C.biUnion id ⊆ Xᶜ := by
      intro v hv
      obtain ⟨Y,hY,hvY⟩ := mem_biUnion.mp hv
      exact hOutside Y hY hvY
    have hSum : ∑ Y ∈ C, incidences G Y X = incidences G (C.biUnion id) X := by
      simp_rw [incidences_comm G _ X,incidences]
      exact (sum_biUnion (fun Y hY Z hZ hNe => hDisjoint hY hZ hNe)).symm
    exact_mod_cast hSum.le.trans (incidences_mono G hCover (Subset.rfl : X ⊆ X))
  have hEdgeLow : (C.card:ℝ)*(d-b+1) - (∑ Y ∈ C, (Y.card:ℝ)) ≤
      ∑ Y ∈ C, (incidences G Y X:ℝ) := by
    rw [show (C.card:ℝ)*(d-b+1) = ∑ _ ∈ C, (d-b+1) by simp [mul_comm]; ring,← sum_sub_distrib]
    exact sum_le_sum hEach
  have hEq : (C.card:ℝ) = (X.card:ℝ)+(h:ℝ) := by exact_mod_cast hDeficit
  have hXn : (X.card:ℝ) ≤ n := by exact_mod_cast X.card_le_univ.trans hn
  have hB := mul_le_mul_of_nonneg_left hXn (show 0 ≤ 2*b by positivity)
  rw [hEq] at hEdgeLow
  nlinarith only [hEdgeLow,hUpper,hUnion,hCount,hB,Nat.cast_nonneg (α := ℝ) X.card]

/-- Specialize the incidence bound to the odd components of an
actual vertex deletion. The deficit equality is the certificate
provided by the Tutte–Berge formula. -/
theorem ordinary_matching_deficit_of_odd_components (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (d b loss : ℝ) (n h : ℕ)
    (hn : Fintype.card V ≤ n) (hb : 0 ≤ b)
    (hLower : ∀ v, d-b ≤ (G.degree v:ℝ))
    (hUpper : (incidences G Xᶜ X:ℝ) ≤ (d+b)*(X.card:ℝ)+loss)
    (hDeficit : (G.induce ((X : Set V)ᶜ)).oddComponents.ncard = X.card+h) :
    (d-b+1)*(h:ℝ) ≤ n+2*b*n+loss := by
  let F := G.induce ((X : Set V)ᶜ)
  let e : ↥((X : Set V)ᶜ) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let Q := F.oddComponents.toFinset
  let part (c : F.ConnectedComponent) := c.supp.toFinset.map e
  let C := Q.image part
  have hMember {c : F.ConnectedComponent} {v : ↥((X : Set V)ᶜ)} :
      v.val ∈ part c ↔ v ∈ c.supp := by
    unfold part
    simp only [mem_map,Set.mem_toFinset]
    exact ⟨fun ⟨w,hw,he⟩ => (e.injective he) ▸ hw,fun hv => ⟨v,hv,rfl⟩⟩
  have hInjective : Function.Injective part := by
    intro c c' h
    obtain ⟨v,hv⟩ := c.nonempty_supp
    have hv' : v ∈ c'.supp := hMember.mp (h ▸ hMember.mpr hv : v.val ∈ part c')
    exact ConnectedComponent.eq_of_common_vertex hv hv'
  have hCount : C.card = X.card+h := by
    rw [show C = Q.image part from rfl,card_image_of_injective _ hInjective]
    exact (Set.ncard_eq_toFinset_card' _).symm.trans hDeficit
  apply ordinary_matching_deficit_incidence_bound G X C d b loss n h hn hb
    ?_ ?_ ?_ ?_ hLower hUpper hCount
  · intro Y hY Z hZ hNe
    obtain ⟨c,_,rfl⟩ := mem_image.mp hY
    obtain ⟨c',_,rfl⟩ := mem_image.mp hZ
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
    exact hNe (congrArg part (ConnectedComponent.eq_of_common_vertex
      (Set.mem_toFinset.mp hw) (hMember.mp hv')))
  · intro Y hY v hv
    obtain ⟨c,_,rfl⟩ := mem_image.mp hY
    obtain ⟨w,_,rfl⟩ := mem_map.mp hv
    exact mem_compl.mpr w.property
  · intro Y hY
    obtain ⟨c,_,rfl⟩ := mem_image.mp hY
    obtain ⟨v,hv⟩ := c.nonempty_supp
    exact ⟨v.val,hMember.mpr hv⟩
  · intro Y hY v hv w hw hadj
    obtain ⟨c,_,rfl⟩ := mem_image.mp hY
    obtain ⟨v',hv',rfl⟩ := mem_map.mp hv
    let w' : ↥((X : Set V)ᶜ) := ⟨w,hw⟩
    have hF : F.Adj v' w' := hadj
    have hc : F.connectedComponentMk v' = c := (ConnectedComponent.mem_supp_iff c v').mp (Set.mem_toFinset.mp hv')
    have hwc : F.connectedComponentMk w' = c := (ConnectedComponent.sound hF.reachable).symm.trans hc
    exact hMember.mpr ((ConnectedComponent.mem_supp_iff c w').mpr hwc : w' ∈ c.supp)

/-- Substitute the degree tolerance and nominal density of the
non-reserve graph in the preceding incidence estimate. This is the
numerical deficiency bound (3.15). -/
theorem ordinary_matching_deficit_bound {d ε γ loss : ℝ} {n h : ℕ}
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hLoss : 0 ≤ loss) (hn : 0 < n)
    (hMass : 1 ≤ ε*n) (hDegree : (2*γ/5)*(n:ℝ) ≤ d-4*ε*(n:ℝ))
    (hDeficit : (d-4*ε*(n:ℝ)+1)*(h:ℝ) ≤ n+8*ε*(n:ℝ)^2+loss) :
    (h:ℝ) ≤ (30/γ)*(ε*(n:ℝ)+loss/n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hMono := mul_le_mul_of_nonneg_right hDegree (Nat.cast_nonneg (α := ℝ) h)
  have hSmall := mul_le_mul_of_nonneg_right hMass hn'.le
  have hFirst : (2*γ/5)*(n:ℝ)*(h:ℝ) ≤ 9*ε*(n:ℝ)^2+loss := by
    nlinarith only [hMono,hDeficit,hSmall,Nat.cast_nonneg (α := ℝ) h]
  have hnEq : (loss/(n:ℝ))*(n:ℝ) = loss := div_mul_cancel₀ _ hn'.ne'
  have hSecond : γ*((h:ℝ)*(n:ℝ)) ≤ 30*(ε*(n:ℝ)^2+loss) := by
    nlinarith only [hFirst,hLoss,mul_nonneg hε (sq_nonneg (n:ℝ))]
  apply (mul_le_mul_iff_of_pos_right hn').mp
  rw [show (30/γ)*(ε*(n:ℝ)+loss/n)*(n:ℝ) = (30*(ε*(n:ℝ)^2+loss))/γ by
    rw [show (30/γ)*(ε*(n:ℝ)+loss/n)*(n:ℝ) =
      30*((ε*(n:ℝ)+loss/n)*(n:ℝ))/γ by ring,add_mul,hnEq]
    ring]
  exact (le_div_iff₀ hγ).mpr (by nlinarith only [hSecond])

/-- An ordinary graph satisfying the initial degree estimates of
Step 2 has a matching with the estimated deficiency rounded up to
any compatible integer. This version obtains the matching via the
Tutte augmentation with the choice of covered vertices left free. -/
theorem exists_ordinary_matching_of_degree_bounds (G : SimpleGraph V) [DecidableRel G.Adj]
    (d ε γ loss : ℝ) (n k : ℕ) (hn : 0 < n) (hOrder : Fintype.card V ≤ n)
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hLoss : 0 ≤ loss)
    (hMass : 1 ≤ ε*n) (hDegree : (2*γ/5)*(n:ℝ) ≤ d-4*ε*(n:ℝ))
    (hLower : ∀ v, d-4*ε*(n:ℝ) ≤ (G.degree v:ℝ))
    (hUpper : ∀ X : Finset V, (incidences G Xᶜ X:ℝ) ≤ (d+4*ε*(n:ℝ))*(X.card:ℝ)+loss)
    (hK : (30/γ)*(ε*(n:ℝ)+loss/n) ≤ k) (hEven : Even (Fintype.card V+k)) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ k := by
  apply exists_matching_of_tutte_deficit_bound G k hEven
  intro X
  have hXFinite := Set.toFinite X
  let X₀ := X.toFinset
  have hX₀ : (X₀ : Set V) = X := Set.coe_toFinset X
  rw [← hX₀]
  let q := (G.induce ((X₀ : Set V)ᶜ)).oddComponents.ncard
  change q ≤ (X₀ : Set V).ncard+k
  rw [Set.ncard_coe_finset]
  by_cases hq : q ≤ X₀.card
  · exact hq.trans (Nat.le_add_right _ _)
  · have hCert : q = X₀.card+(q-X₀.card) := by omega
    have h := ordinary_matching_deficit_of_odd_components G X₀ d (4*ε*n) loss n
      (q-X₀.card) hOrder (by positivity) hLower (hUpper X₀) hCert
    have h' := ordinary_matching_deficit_bound hγ hε hLoss hn hMass hDegree
      (by nlinarith only [h])
    have hCap : q-X₀.card ≤ k := by exact_mod_cast h'.trans hK
    omega

end OverfullWork.ChenShan
