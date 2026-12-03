module

public import OverfullWork.ChenShanParityForest
public import OverfullWork.ChenShanBoundarySecondCoreInput
public import OverfullWork.ChenShanBoundaryCorePacking

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V Q E : Type*} [Fintype V] [Fintype Q]

omit [Fintype Q] in
private theorem quotient_disjoint_incidence_card [DecidableEq E] (ends : E → Q × Q) (A B : Finset E)
    (hDis : Disjoint A B) (q : Q) :
    (quotientIncidences ends (A ∪ B) q).card =
      (quotientIncidences ends A q).card + (quotientIncidences ends B q).card := by
  simp only [quotientIncidences,filter_union]
  exact card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))

set_option maxHeartbeats 550000 in
/-- Keep the prescribed copies of a perfect matching, then add
at most one fewer joining copy than there are core labels. The
uncovered part of each original core has even order. Vertices
assigned to a core label but lying outside its original core
must already be covered by prescribed copies. -/
theorem compress_matching_with_fixed_boundary (G : MultiGraph V) (P : QuotientParts V Q)
    (S : Q → Finset V) (H K : Finset (Copies G))
    (hPerfect : ∀ v, (quotientIncidences (ends G) H v).card = 1)
    (hKH : K ⊆ H) (hCore : ∀ q, S q ⊆ P.shore {q})
    (hAdded : ∀ q, ∀ v ∈ P.shore {q}, v ∉ S q → v ∈ boundaryColorVertices G K) :
    ∃ F : Finset (Copies G), K ⊆ F ∧ F ⊆ H ∧
      (F \ K).card ≤ Fintype.card Q - 1 ∧
      (∀ e ∈ F, e ∉ K → e ∈ P.real G) ∧
      (∀ q, Even ((S q) \ boundaryColorVertices G F).card) ∧
      (quotientCopySupport (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (F \ K)).IsAcyclic ∧
      Set.InjOn (fun e => s(P.part (ends G e).1,P.part (ends G e).2)) ↑(F \ K) := by
  let ep (e : Copies G) := (P.part (ends G e).1,P.part (ends G e).2)
  let L := (H \ K) ∩ P.real G
  have hLoop (e : Copies G) (he : e ∈ L) : (ep e).1 ≠ (ep e).2 :=
    (P.mem_real_iff G e).mp (mem_inter.mp he).2
  obtain ⟨D,hDL,hSize,hForest,hParity,hInj⟩ := quotient_parity_spanning_forest ep L hLoop
  let F := K ∪ D
  have hKF : K ⊆ F := subset_union_left
  have hFH : F ⊆ H := union_subset hKH (fun _ he => (mem_sdiff.mp (mem_inter.mp (hDL he)).1).1)
  have hRealD : D ⊆ P.real G := fun _ he => (mem_inter.mp (hDL he)).2
  have hDNotK : Disjoint K D := Finset.disjoint_left.mpr (fun _ hk hd =>
    (mem_sdiff.mp (mem_inter.mp (hDL hd)).1).2 hk)
  have hChange : F \ K ⊆ D := by
    intro e he
    obtain ⟨ht,hn⟩ := mem_sdiff.mp he
    exact (mem_union.mp ht).resolve_left hn
  have hJoin : F \ K = D := by
    apply le_antisymm hChange
    intro e he
    exact mem_sdiff.mpr ⟨mem_union_right _ he,fun h => Finset.disjoint_left.mp hDNotK h he⟩
  refine ⟨F,hKF,hFH,(card_le_card hChange).trans hSize,fun e he hn =>
    hRealD (hChange (mem_sdiff.mpr ⟨he,hn⟩)),?_,?_,?_⟩
  rotate_left
  · simpa only [hJoin,ep] using hForest
  · simpa only [hJoin] using hInj
  have hHcover : boundaryColorVertices G H = univ := eq_univ_iff_forall.mpr (fun v =>
    (mem_boundaryColorVertices G H v).mpr (card_pos.mp (by rw [hPerfect]; decide)))
  have hFmatch (v : V) : (quotientIncidences (ends G) F v).card ≤ 1 :=
    (card_le_card (filter_subset_filter _ hFH)).trans_eq (hPerfect v)
  have hFreal : F ∩ P.real G = (K ∩ P.real G) ∪ D := by
    ext e
    simp only [F,mem_inter,mem_union]
    have h := fun hd => hRealD (x := e) hd
    tauto
  have hHreal : H ∩ P.real G = (K ∩ P.real G) ∪ L := by
    ext e
    simp only [L,mem_inter,mem_union,mem_sdiff]
    have h := fun hk => hKH (x := e) hk
    tauto
  have hLK : Disjoint (K ∩ P.real G) L := Finset.disjoint_left.mpr (fun _ hk hl =>
    (mem_sdiff.mp (mem_inter.mp hl).1).2 (mem_inter.mp hk).1)
  have hDK : Disjoint (K ∩ P.real G) D := hDNotK.mono_left inter_subset_left
  intro q
  have hFull := boundary_color_shore_parity G H (P.shore {q}) (fun v => (hPerfect v).le)
  rw [hHcover,inter_univ] at hFull
  have hCount : (crossingCopies (ends G) F (P.shore {q})).card % 2 = (P.shore {q}).card % 2 := by
    rw [hFull,boundary_crossing_copies_of_quotient_shore,
      boundary_crossing_copies_of_quotient_shore,hFreal,hHreal]
    change (quotientIncidences ep ((K ∩ P.real G) ∪ D) q).card % 2 =
      (quotientIncidences ep ((K ∩ P.real G) ∪ L) q).card % 2
    rw [quotient_disjoint_incidence_card ep _ _ hDK,quotient_disjoint_incidence_card ep _ _ hLK]
    have h := hParity q
    omega
  apply boundary_second_core_uncovered_even P G F (S q) q (hCore q) ?_ hFmatch hCount
  intro v hv hn
  obtain ⟨e,he⟩ := (mem_boundaryColorVertices G K v).mp (hAdded q v hv hn)
  have ⟨heK,heI⟩ := mem_filter.mp he
  exact (mem_boundaryColorVertices G F v).mpr ⟨e,mem_filter.mpr ⟨hKF heK,heI⟩⟩

omit [Fintype V] in
/-- Join the internal completions of any finite family of disjoint
cores to the prescribed matching. Every new copy is internal to
one core. -/
theorem cluster_matching_union_degree (G : MultiGraph V) (S : Q → Finset V)
    (hDis : Pairwise fun q r => Disjoint (S q) (S r))
    (F : Finset (Copies G)) (J : Q → Finset (Copies G))
    (hF : ∀ v, (quotientIncidences (ends G) F v).card ≤ 1)
    (hExt : ∀ v, (∀ q, v ∉ S q) → (quotientIncidences (ends G) F v).card = 1)
    (hInternal : ∀ q e, e ∈ J q → (ends G e).1 ∈ S q ∧ (ends G e).2 ∈ S q)
    (hJ : ∀ q v, v ∈ S q →
      (quotientIncidences (ends G) (J q) v).card =
        if (quotientIncidences (ends G) F v).Nonempty then 0 else 1) :
    ∀ v, (quotientIncidences (ends G) (F ∪ univ.biUnion J) v).card = 1 := by
  let U := univ.biUnion J
  let H := F ∪ U
  have hU (v : V) (e : Copies G) (he : e ∈ quotientIncidences (ends G) U v) :
      ∃ q, v ∈ S q ∧ e ∈ quotientIncidences (ends G) (J q) v := by
    obtain ⟨heU,hi⟩ := mem_filter.mp he
    obtain ⟨q,_,heJ⟩ := mem_biUnion.mp heU
    have hh := hInternal q e heJ
    exact ⟨q,hi.elim (fun h => h ▸ hh.1) (fun h => h ▸ hh.2),mem_filter.mpr ⟨heJ,hi⟩⟩
  have hUq (q : Q) (v : V) (hv : v ∈ S q) :
      quotientIncidences (ends G) U v = quotientIncidences (ends G) (J q) v := by
    ext e
    constructor
    · intro he
      obtain ⟨r,hr,he'⟩ := hU v e he
      have heq : q = r := by
        by_contra hn
        exact Finset.disjoint_left.mp (hDis hn) hv hr
      exact heq.symm ▸ he'
    · intro he
      obtain ⟨heJ,heI⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨q,mem_univ _,heJ⟩,heI⟩
  intro v
  have hUnion : quotientIncidences (ends G) H v =
      quotientIncidences (ends G) F v ∪ quotientIncidences (ends G) U v := by
    simp only [H,quotientIncidences,filter_union]
  rw [hUnion]
  by_cases hv : ∃ q, v ∈ S q
  · obtain ⟨q,hv⟩ := hv
    rw [hUq q v hv]
    by_cases hOcc : (quotientIncidences (ends G) F v).Nonempty
    · have hZero := hJ q v hv
      rw [ite_eq_left hOcc] at hZero
      rw [card_eq_zero.mp hZero,union_empty]
      exact le_antisymm (hF v) (card_pos.mpr hOcc)
    · have hEmpty := not_nonempty_iff_eq_empty.mp hOcc
      rw [hEmpty,empty_union]
      simpa only [ite_eq_right hOcc] using hJ q v hv
  · have hEmpty : quotientIncidences (ends G) U v = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun e he => hv (let ⟨q,hv,_⟩ := hU v e he; ⟨q,hv⟩))
    rw [hEmpty,union_empty]
    exact hExt v (fun q h => hv ⟨q,h⟩)

omit [Fintype V] in
/-- Join the internal completions of any finite family of disjoint
cores to the prescribed matching. Every new copy is internal to
one core. -/
theorem assemble_cluster_matching_completion (G : MultiGraph V) (S : Q → Finset V)
    (hDis : Pairwise fun q r => Disjoint (S q) (S r))
    (F : Finset (Copies G)) (J : Q → Finset (Copies G))
    (hF : ∀ v, (quotientIncidences (ends G) F v).card ≤ 1)
    (hExt : ∀ v, (∀ q, v ∉ S q) → (quotientIncidences (ends G) F v).card = 1)
    (hInternal : ∀ q e, e ∈ J q → (ends G e).1 ∈ S q ∧ (ends G e).2 ∈ S q)
    (hJ : ∀ q v, v ∈ S q →
      (quotientIncidences (ends G) (J q) v).card =
        if (quotientIncidences (ends G) F v).Nonempty then 0 else 1) :
    ∃ H : Finset (Copies G), F ⊆ H ∧
      (∀ v, (quotientIncidences (ends G) H v).card = 1) ∧
      ∀ e ∈ H, e ∉ F → ∃ q, (ends G e).1 ∈ S q ∧ (ends G e).2 ∈ S q := by
  refine ⟨F ∪ univ.biUnion J,subset_union_left,
    cluster_matching_union_degree G S hDis F J hF hExt hInternal hJ,?_⟩
  intro e he hn
  obtain ⟨q,_,heq⟩ := mem_biUnion.mp ((mem_union.mp he).resolve_left hn)
  exact ⟨q,hInternal q e heq⟩

set_option maxHeartbeats 1000000 in
/-- Complete a prescribed matching inside finitely many ordinary
cores with even uncovered sets. The prescribed copies can come
from a separate host after their transfer to the original graph. -/
theorem exists_cluster_completion_of_even_uncovered (α γ ν τ σ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α / 8) (hσ : 0 < σ) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      ∀ {V Q : Type*} [Fintype V] [Fintype Q]
        (G : MultiGraph V) (S : Q → Finset V)
        (_hDis : Pairwise fun q r => Disjoint (S q) (S r))
        (F : Finset (Copies G)) (Δ : Q → ℝ),
      (∀ v, (quotientIncidences (ends G) F v).card ≤ 1) →
      (∀ v, (∀ q, v ∉ S q) → (quotientIncidences (ends G) F v).card = 1) →
      (∀ q, Even ((S q) \ boundaryColorVertices G F).card) →
      (∀ q, N ≤ (S q).card ∧ α * ((S q).card : ℝ) ≤ Δ q ∧
        1 ≤ Δ q - γ * (S q).card ∧
        (∀ v : ↥(S q), |(((G.supportGraph.induce (S q : Set V)).degree v) : ℝ) - Δ q| ≤
          ε * (S q).card) ∧
        KLOS.ExpandsInside (G.supportGraph.induce (S q : Set V)) ν τ univ ∧
        (2 * F.card : ℝ) ≤ ε * (S q).card ∧ 1 ≤ ε * (S q).card) →
      ∃ J : Finset (Copies G), F ⊆ J ∧
        (∀ v, (quotientIncidences (ends G) J v).card = 1) ∧
        ∀ e ∈ J, e ∉ F → ∃ q, (ends G e).1 ∈ S q ∧ (ends G e).2 ∈ S q := by
  obtain ⟨ε,_,N,hε,_,hPack⟩ := exists_boundary_core_packing_of_covered α γ ν τ σ
    hα hαOne hγ hν hντ hτ hσ
  refine ⟨ε,N,hε,?_⟩
  intro V Q _ _ G S hDis F Δ hF hExt hEven hRobust
  have hLocal (q : Q) : ∃ L : Finset (Copies G),
      (∀ e ∈ L, (ends G e).1 ∈ S q ∧ (ends G e).2 ∈ S q) ∧
      ∀ v ∈ S q, (quotientIncidences (ends G) L v).card =
        if (quotientIncidences (ends G) F v).Nonempty then 0 else 1 := by
    obtain ⟨hN,hDense,hRoom,hDegree,hExpand,hSize,hLoad⟩ := hRobust q
    let covered := concreteBoundaryCoreCovered G (S q) F
    have hCov (v : ↥(S q)) : v ∈ covered ↔ v.val ∈ boundaryColorVertices G F := by
      rw [mem_boundaryColorVertices]
      simp [covered,concreteBoundaryCoreCovered,Finset.Nonempty,quotientIncidences]
    have hCoverSize : (covered.card : ℝ) ≤ ε * (S q).card := by
      have hEq : covered.card = ((S q) ∩ boundaryColorVertices G F).card := by
        rw [concrete_boundary_core_covered_card]
        congr 1
        ext v
        simp only [mem_filter,mem_inter,mem_boundaryColorVertices,Finset.Nonempty,quotientIncidences]
      have hNat := (card_le_card (inter_subset_right : (S q) ∩ boundaryColorVertices G F ⊆ _)).trans
        (boundaryColorVertices_card_le G F)
      rw [hEq]
      exact (by exact_mod_cast hNat : (((S q) ∩ boundaryColorVertices G F).card : ℝ) ≤
        2 * F.card).trans hSize
    let eqv : ↥((covered : Set ↥(S q))ᶜ) ≃ ↥((S q) \ boundaryColorVertices G F) :=
      { toFun := fun v => ⟨v.val.val,mem_sdiff.mpr ⟨v.val.property,fun hw => v.property ((hCov v.val).mpr hw)⟩⟩
        invFun := fun v => ⟨⟨v.val,(mem_sdiff.mp v.property).1⟩,
          fun hw => (mem_sdiff.mp v.property).2 ((hCov _).mp hw)⟩
        left_inv := by intro v; rfl
        right_inv := by intro v; rfl }
    have hEven' : Even (Fintype.card ↥((covered : Set ↥(S q))ᶜ)) := by
      rw [Fintype.card_congr eqv,Fintype.card_coe]
      exact hEven q
    obtain ⟨L,_,_,_,hEnds,hDeg,_,_⟩ := hPack G (S q) (Δ q) (fun _ : Unit => F)
      hN hDense (by simpa using hRoom) hDegree hExpand (fun _ => hCoverSize)
      (fun _ => hEven') (fun v => by
        have hz := card_le_univ ((univ : Finset Unit).filter (fun _ => v ∈ covered))
        have hm : (((univ : Finset Unit).filter (fun _ => v ∈ covered)).card : ℝ) ≤ 1 := by
          simpa only [Fintype.card_unit,Nat.cast_one] using
            (show (((univ : Finset Unit).filter (fun _ => v ∈ covered)).card : ℝ) ≤
              Fintype.card Unit by exact_mod_cast hz)
        exact hm.trans hLoad)
    refine ⟨L (),hEnds (),?_⟩
    intro v hv
    simpa [Finset.Nonempty,quotientIncidences] using hDeg () ⟨v,hv⟩
  choose L hEnds hDeg using hLocal
  exact assemble_cluster_matching_completion G S hDis F L hF hExt hEnds hDeg

omit [Fintype V] [Fintype Q] in
/-- Completing the compressed matching does not change its
protected boundary when the added copies avoid that boundary. -/
theorem completed_matching_keeps_protected_copies {E : Type*} [DecidableEq E]
    (H K F J boundary : Finset E)
    (hHK : H ∩ boundary ⊆ K) (hKF : K ⊆ F)
    (hFH : F ⊆ H) (hFJ : F ⊆ J)
    (hInside : ∀ e ∈ J, e ∉ F → e ∉ boundary) :
    J ∩ boundary = H ∩ boundary := by
  ext e
  simp only [mem_inter]
  constructor
  · rintro ⟨heJ,hp⟩
    have heF : e ∈ F := by
      by_contra hn
      exact hInside e heJ hn hp
    exact ⟨hFH heF,hp⟩
  · rintro ⟨heH,hp⟩
    exact ⟨hFJ (hKF (hHK (mem_inter.mpr ⟨heH,hp⟩))),hp⟩

omit [Fintype V] in
/-- Transfer the compressed copies out of the auxiliary graph
once each selected copy exists in the original graph. The map
preserves all incidence counts and the covered vertices. -/
theorem transfer_cluster_matching_copies (G G' : MultiGraph V) (F : Finset (Copies G'))
    (hAvail : ∀ e ∈ F, e.2.val < G.mult e.1) :
    ∃ inc : ↥F ↪ Copies G,
      (∀ e, (inc e).1 = e.val.1) ∧
      let F' := (univ : Finset ↥F).map inc
      F'.card = F.card ∧
        (∀ v, (quotientIncidences (ends G) F' v).card = (quotientIncidences (ends G') F v).card) ∧
        boundaryColorVertices G F' = boundaryColorVertices G' F := by
  let inc : ↥F ↪ Copies G :=
    ⟨fun e => ⟨e.val.1,⟨e.val.2.val,hAvail e.val e.property⟩⟩,fun e f h => by
      apply Subtype.ext
      have h₁ := congrArg Sigma.fst h
      have h₂ := congrArg (fun c : Copies G => c.2.val) h
      change e.val.1 = f.val.1 at h₁
      change e.val.2.val = f.val.2.val at h₂
      exact Sigma.ext h₁ ((Fin.heq_ext_iff (congrArg G'.mult h₁)).mpr h₂)⟩
  let F' := (univ : Finset ↥F).map inc
  have hInc (e : ↥F) (v : V) : Incident (ends G) (inc e) v ↔ Incident (ends G') e.val v := Iff.rfl
  have hCard (v : V) : (quotientIncidences (ends G) F' v).card =
      (quotientIncidences (ends G') F v).card := by
    apply card_bij (fun e he => ((mem_map.mp (mem_filter.mp he).1).choose : ↥F).val)
    · intro e he
      let f : ↥F := (mem_map.mp (mem_filter.mp he).1).choose
      have he' : inc f = e := (mem_map.mp (mem_filter.mp he).1).choose_spec.2
      have hi : Incident (ends G) (inc f) v := he'.symm ▸ (mem_filter.mp he).2
      change f.val ∈ quotientIncidences (ends G') F v
      exact mem_filter.mpr ⟨f.property,(hInc f v).mp hi⟩
    · intro e he f hf h
      have hr := (mem_map.mp (mem_filter.mp he).1).choose_spec.2
      have hs := (mem_map.mp (mem_filter.mp hf).1).choose_spec.2
      exact hr.symm.trans ((congrArg inc (Subtype.ext h)).trans hs)
    · intro e he
      let z : ↥F := ⟨e,(mem_filter.mp he).1⟩
      have hz : inc z ∈ quotientIncidences (ends G) F' v := mem_filter.mpr
        ⟨mem_map.mpr ⟨z,mem_univ _,rfl⟩,(hInc z v).mpr (mem_filter.mp he).2⟩
      have hh := (mem_map.mp (mem_filter.mp hz).1).choose_spec.2
      exact ⟨inc z,hz,congrArg Subtype.val (inc.injective hh)⟩
  refine ⟨inc,fun _ => rfl,?_,hCard,?_⟩
  · rw [card_map,card_univ,Fintype.card_coe]
  · ext v
    rw [mem_boundaryColorVertices,mem_boundaryColorVertices,← card_pos,← card_pos,hCard]

end OverfullWork.ChenShan
