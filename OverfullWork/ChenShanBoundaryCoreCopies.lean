module

public import OverfullWork.ChenShanBoundaryGlue
public import OverfullWork.SimpleColouringBridge

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V : Type*}

theorem coreEdge_mult_pos (G : MultiGraph V) (S : Finset V)
    (P : SimpleGraph ↥S) (hP : P ≤ G.supportGraph.induce (S : Set V))
    (e : Sym2 ↥S) (he : e ∈ P.edgeSet) : 0 < G.mult (Sym2.map Subtype.val e) := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    have h : P.Adj x y := he
    exact hP h

noncomputable def coreCopyEmbedding (G : MultiGraph V) (S : Finset V)
    (P : SimpleGraph ↥S) (hP : P ≤ G.supportGraph.induce (S : Set V)) :
    ↥P.edgeFinset ↪ Copies G where
  toFun e := ⟨Sym2.map Subtype.val e.val,⟨0,coreEdge_mult_pos G S P hP e.val
    (mem_edgeFinset.mp e.property)⟩⟩
  inj' := by
    intro e f h
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Sigma.fst h))

/-- Use the first copy of each support edge. The rule is independent of
which internal matching contains that edge. -/
noncomputable def ordinaryCoreCopies (G : MultiGraph V) (S : Finset V)
    (P : SimpleGraph ↥S) (hP : P ≤ G.supportGraph.induce (S : Set V)) : Finset (Copies G) :=
  P.edgeFinset.attach.map (coreCopyEmbedding G S P hP)

theorem ordinary_core_copy_mem (G : MultiGraph V) (S : Finset V)
    (P : SimpleGraph ↥S) (hP : P ≤ G.supportGraph.induce (S : Set V)) (e : Copies G) :
    e ∈ ordinaryCoreCopies G S P hP ↔
      ∃ f ∈ P.edgeFinset, Sym2.map Subtype.val f = e.1 ∧ e.2.val = 0 := by
  constructor
  · intro he
    obtain ⟨f,_,rfl⟩ := mem_map.mp he
    exact ⟨f.val,f.property,rfl,rfl⟩
  · rintro ⟨f,hf,he,hi⟩
    refine mem_map.mpr ⟨⟨f,hf⟩,mem_attach _ _,?_⟩
    cases e with
    | mk e j =>
      change Sym2.map Subtype.val f = e at he
      subst e
      have hj : (⟨0,coreEdge_mult_pos G S P hP f (mem_edgeFinset.mp hf)⟩ : Fin _) = j :=
        Fin.ext hi.symm
      exact congrArg (fun j => (⟨Sym2.map Subtype.val f,j⟩ : Copies G)) hj

theorem ordinary_core_copy_endpoints (G : MultiGraph V) (S : Finset V)
    (P : SimpleGraph ↥S) (hP : P ≤ G.supportGraph.induce (S : Set V)) (e : Copies G)
    (he : e ∈ ordinaryCoreCopies G S P hP) : (ends G e).1 ∈ S ∧ (ends G e).2 ∈ S := by
  obtain ⟨f,_,hf,_⟩ := (ordinary_core_copy_mem G S P hP e).mp he
  have h (v : V) (hv : v ∈ e.1) : v ∈ S := by
    rw [← hf] at hv
    obtain ⟨w,_,rfl⟩ := Sym2.mem_map.mp hv
    exact w.property
  have h₁ : (ends G e).1 ∈ e.1 := by rw [← endpoints_eq e.1]; exact Sym2.mem_iff.mpr (Or.inl rfl)
  have h₂ : (ends G e).2 ∈ e.1 := by rw [← endpoints_eq e.1]; exact Sym2.mem_iff.mpr (Or.inr rfl)
  exact ⟨h _ h₁,h _ h₂⟩

theorem ordinary_core_copies_mono (G : MultiGraph V) (S : Finset V)
    (P Q : SimpleGraph ↥S) (hP : P ≤ G.supportGraph.induce (S : Set V))
    (hQ : Q ≤ G.supportGraph.induce (S : Set V)) (hPQ : P ≤ Q) :
    ordinaryCoreCopies G S P hP ⊆ ordinaryCoreCopies G S Q hQ := by
  intro e he
  obtain ⟨f,hf,heq,hi⟩ := (ordinary_core_copy_mem G S P hP e).mp he
  exact (ordinary_core_copy_mem G S Q hQ e).mpr ⟨f,edgeFinset_mono hPQ hf,heq,hi⟩

theorem ordinary_core_copies_disjoint (G : MultiGraph V) (S : Finset V)
    (P Q : SimpleGraph ↥S) (hP : P ≤ G.supportGraph.induce (S : Set V))
    (hQ : Q ≤ G.supportGraph.induce (S : Set V)) (hPQ : Disjoint P Q) :
    Disjoint (ordinaryCoreCopies G S P hP) (ordinaryCoreCopies G S Q hQ) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  obtain ⟨p,hp,hp',_⟩ := (ordinary_core_copy_mem G S P hP e).mp he
  obtain ⟨q,hq,hq',_⟩ := (ordinary_core_copy_mem G S Q hQ e).mp he'
  have h : p = q := Sym2.map.injective Subtype.val_injective (hp'.trans hq'.symm)
  exact Finset.disjoint_left.mp (disjoint_edgeFinset.mpr hPQ) hp (h.symm ▸ hq)

/-- The lift preserves the number of incidences at a core vertex. -/
theorem ordinary_core_copy_incidence_card (G : MultiGraph V) (S : Finset V)
    (P : SimpleGraph ↥S) (hP : P ≤ G.supportGraph.induce (S : Set V)) (v : ↥S) :
    (quotientIncidences (ends G) (ordinaryCoreCopies G S P hP) v.val).card =
      (P.neighborSet v).ncard := by
  have hDegree : (P.incidenceFinset v).card = (P.neighborSet v).ncard := by
    rw [card_incidenceFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset,Set.toFinset_card]
    exact Nat.card_eq_fintype_card.symm
  rw [← hDegree]
  symm
  apply card_bij (fun f hf => coreCopyEmbedding G S P hP ⟨f,(incidenceFinset_subset P v) hf⟩)
  · intro f hf
    refine mem_filter.mpr ⟨mem_map.mpr ⟨_,mem_attach _ _,rfl⟩,(incident_iff _ _ _).mpr ?_⟩
    exact Sym2.mem_map.mpr ⟨v,(mem_incidenceFinset.mp hf).2,rfl⟩
  · intro f hf g hg he
    exact congrArg Subtype.val ((coreCopyEmbedding G S P hP).injective he)
  · intro e he
    obtain ⟨hCopy,hInc⟩ := mem_filter.mp he
    obtain ⟨f,_,rfl⟩ := mem_map.mp hCopy
    obtain ⟨w,hw,hwv⟩ := Sym2.mem_map.mp ((incident_iff G _ v.val).mp hInc)
    have h : w = v := Subtype.ext hwv
    refine ⟨f.val,mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp f.property,h ▸ hw⟩,rfl⟩

/-- Every round of an ordinary matching history lifts to actual
copies with its degrees and all disjointness relations unchanged. -/
theorem ordinary_matching_history_lifts (G : MultiGraph V) (S : Finset V)
    (P : SimpleGraph ↥S) (hP : P ≤ G.supportGraph.induce (S : Set V))
    {q : ℕ} (H : OrdinaryMatchingHistory P q) :
    ∃ F : Fin q → Finset (Copies G),
      (∀ c e, e ∈ F c → (ends G e).1 ∈ S ∧ (ends G e).2 ∈ S) ∧
      (∀ c (v : ↥S), (quotientIncidences (ends G) (F c) v.val).card =
        if v ∈ H.omitted c then 0 else 1) ∧
      (∀ c c', c ≠ c' → Disjoint (F c) (F c')) ∧
      (∀ c, F c ⊆ ordinaryCoreCopies G S H.used (H.used_le.trans hP)) := by
  let hRound (c : Fin q) := le_trans (H.host c) hP
  refine ⟨fun c => ordinaryCoreCopies G S (H.round c) (hRound c),?_,?_,?_,?_⟩
  · intro c e he
    exact ordinary_core_copy_endpoints G S _ _ e he
  · intro c v
    rw [ordinary_core_copy_incidence_card]
    by_cases hv : v ∈ H.omitted c
    · simpa only [ite_eq_left hv] using H.degree c v
    · simpa only [ite_eq_right hv] using H.degree c v
  · intro c c' hne
    exact ordinary_core_copies_disjoint G S _ _ _ _ (H.edges_disjoint hne)
  · intro c
    exact ordinary_core_copies_mono G S _ _ _ _ (le_iSup H.round c)

end OverfullWork.ChenShan
