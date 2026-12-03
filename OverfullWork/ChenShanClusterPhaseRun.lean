module

public import OverfullWork.ChenShanClusterPhaseColouring

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

variable {V I : Type*} [Fintype V]

noncomputable local instance (priority := high) phaseDecAdj (H : SimpleGraph V) :
    DecidableRel H.Adj := Classical.decRel _

omit [Fintype V] in
theorem ofSimpleGraph_sdiff_eq_subtract (G N : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel N.Adj] [DecidableRel (G \ N).Adj] :
    ofSimpleGraph (G \ N) = (ofSimpleGraph G).subtractCopies (ofSimpleGraph N) := by
  apply MultiGraph.ext_mult
  intro e
  induction e using Sym2.inductionOn with
  | hf x y =>
    by_cases hG : G.Adj x y <;> by_cases hN : N.Adj x y <;>
      simp [ofSimpleGraph,subtractCopies,mem_edgeSet,hG,hN]

/-- A cut that interrupts the phase by separating two core
majorities carrying the same label. -/
def ClusterRefiningCut {J : Type*} (G : SimpleGraph V) (U : I → Finset V)
    (index : I → J) (h b : ℕ) : Prop :=
  ∃ X : Finset V, Odd X.card ∧ (ofSimpleGraph G).cutSize X ≤ h + b ∧
    ∃ i j, index i = index j ∧ ¬ (coreMajorityIn (U i) X ↔ coreMajorityIn (U j) X)

/-- Every still-available edge of a phase class remains an
exceptional-to-core edge within one group, as required by Lemma 5.23. -/
theorem cluster_phase_class_residual_hypotheses [Fintype I] {J : Type*}
    (G F M : SimpleGraph V) (U : I → Finset V) (index : I → J)
    (E : Finset V) (label : V → Option J) (chosen : E → I)
    (hE : E ⊆ (univ.biUnion U)ᶜ)
    (hGroup : ∀ i v, v ∈ U i → label v = some (index i))
    (hM : M ≤ clusterPhaseGraph G U index E label chosen)
    (hDeg : ∀ v, M.degree v ≤ 1) :
    let R := M ⊓ F
    R ≤ F ∧ (∀ v, R.degree v ≤ 1) ∧
      (∀ x y, R.Adj x y → label x = label y) ∧
      ∀ x y, R.Adj x y → (x ∉ univ.biUnion U ↔ y ∈ univ.biUnion U) := by
  intro R
  have hSub : R ≤ M := inf_le_left
  have hOut (v : E) : v.val ∉ univ.biUnion U := mem_compl.mp (hE v.property)
  have hIn {i : I} {x : V} (hx : x ∈ U i) : x ∈ univ.biUnion U :=
    mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  refine ⟨inf_le_right,fun v => (R.degree_le_of_le hSub).trans (hDeg v),?_,?_⟩
  · intro x y hxy
    have hAd : (clusterPhaseGraph G U index E label chosen).Adj x y := hM (hSub hxy)
    rcases hAd.2 with ⟨v,hv,i,_,hy,hx⟩ | ⟨v,hv,i,_,hx,hy⟩
    · exact hx.trans (hGroup i y hy).symm
    · exact (hGroup i x hx).trans hy.symm
  · intro x y hxy
    have hAd : (clusterPhaseGraph G U index E label chosen).Adj x y := hM (hSub hxy)
    rcases hAd.2 with ⟨v,rfl,i,_,hy,_⟩ | ⟨v,rfl,i,_,hx,_⟩
    · exact iff_of_true (hOut v) (hIn hy)
    · exact iff_of_false (not_not_intro (hIn hx)) (hOut v)

/-- Absence of a refining cut gives the majority agreement
hypothesis in Lemma 5.23. -/
theorem cluster_majority_agreement_of_no_refining_cut {J : Type*}
    (G : SimpleGraph V) (U : I → Finset V) (index : I → J) (h b : ℕ)
    (hn : ¬ ClusterRefiningCut G U index h b)
    (X : Finset V) (hOdd : Odd X.card) (hCut : (ofSimpleGraph G).cutSize X ≤ h + b)
    (i j : I) (hij : index i = index j) :
    coreMajorityIn (U i) X ↔ coreMajorityIn (U j) X := by
  by_contra hDifferent
  exact hn ⟨X,hOdd,hCut,i,j,hij,hDifferent⟩

/-- Deleting a matching removes exactly its available edges
from a phase class. This transports the loss bound of Lemma 5.23. -/
theorem cluster_class_after_matching_deletion (M F N : SimpleGraph V) :
    (M ⊓ (F \ N)).edgeFinset = (M ⊓ F).edgeFinset \ N.edgeFinset := by
  ext e
  induction e using Sym2.inductionOn with
  | hf x y =>
    simp only [mem_edgeFinset,mem_edgeSet,mem_sdiff,inf_adj,sdiff_adj,and_assoc]

/-- Convert an application of Lemma 5.23 into the simple graph
and loss bound consumed by the phase iteration. -/
theorem cluster_phase_residual_step (F M N : SimpleGraph V) (h c₁ : ℕ)
    (hLoss : ((M ⊓ F).edgeFinset \ N.edgeFinset).card ≤ c₁)
    (hReg : ((ofSimpleGraph F).subtractCopies (ofSimpleGraph N)).IsRegularOfDegree h)
    (hNo : ((ofSimpleGraph F).subtractCopies (ofSimpleGraph N)).NoOddOverfull h) :
    let H := F \ N
    H ≤ F ∧ ((M ⊓ H).edgeFinset).card ≤ c₁ ∧
      (ofSimpleGraph H).IsRegularOfDegree h ∧ (ofSimpleGraph H).NoOddOverfull h := by
  intro H
  have hFG : H ≤ F := fun _ _ h => h.1
  have hEdges : (M ⊓ H).edgeFinset = (M ⊓ F).edgeFinset \ N.edgeFinset :=
    cluster_class_after_matching_deletion M F N
  have hGraph : ofSimpleGraph H = (ofSimpleGraph F).subtractCopies (ofSimpleGraph N) :=
    ofSimpleGraph_sdiff_eq_subtract F N
  exact ⟨hFG,hEdges.symm ▸ hLoss,hGraph.symm ▸ hReg,hGraph.symm ▸ hNo⟩

private theorem run_until_stop {A : Type*} (a : A) (d : ℕ) (Valid Stop : ℕ → A → Prop)
    (hInit : Valid 0 a)
    (hStep : ∀ p < d, ∀ F, Valid p F → ¬ Stop p F → ∃ F', Valid (p + 1) F') :
    ∃ p ≤ d, ∃ F, Valid p F ∧ (p = d ∨ Stop p F) := by
  classical
  have hRun (s : ℕ) (hs : s ≤ d) : ∃ p ≤ s, ∃ F, Valid p F ∧ (p = s ∨ Stop p F) := by
    induction s with
    | zero => exact ⟨0,le_rfl,a,hInit,Or.inl rfl⟩
    | succ s ih =>
      obtain ⟨p,hp,F,hF,hEnd⟩ := ih (Nat.le_trans (Nat.le_succ s) hs)
      rcases hEnd with rfl | hEnd
      · by_cases hStop : Stop p F
        · exact ⟨p,Nat.le_succ _,F,hF,Or.inr hStop⟩
        · obtain ⟨F',hF'⟩ := hStep p (Nat.lt_of_succ_le hs) F hF hStop
          exact ⟨p+1,le_rfl,F',hF',Or.inl rfl⟩
      · exact ⟨p,hp.trans (Nat.le_succ _),F,hF,Or.inr hEnd⟩
  exact hRun d le_rfl

set_option maxHeartbeats 600000 in
/-- Run one phase until its palette is exhausted or the next
colour is interrupted by a refining cut. Surviving edges in each
processed class fit the loss allowance for one application of
Lemma 5.23. -/
theorem exists_cluster_phase_run {J : Type*} (G : SimpleGraph V) (U : I → Finset V)
    (index : I → J) (h b d c₁ : ℕ) (M : ℕ → SimpleGraph V)
    (hReg : (ofSimpleGraph G).IsRegularOfDegree h) (hNo : (ofSimpleGraph G).NoOddOverfull h)
    (Ready : ℕ → SimpleGraph V → Prop) (hReady : Ready 0 G)
    (hStep : ∀ (p : ℕ), p < d → ∀ F : SimpleGraph V, F ≤ G →
      (ofSimpleGraph F).IsRegularOfDegree (h - p) → (ofSimpleGraph F).NoOddOverfull (h - p) →
      Ready p F → ¬ ClusterRefiningCut F U index (h - p) b →
      ∃ H : SimpleGraph V, H ≤ F ∧ Ready (p + 1) H ∧
        ((M p ⊓ H).edgeFinset).card ≤ c₁ ∧
        (ofSimpleGraph H).IsRegularOfDegree (h - (p + 1)) ∧
        (ofSimpleGraph H).NoOddOverfull (h - (p + 1))) :
    ∃ (p : ℕ) (F : SimpleGraph V), p ≤ d ∧ F ≤ G ∧
      (ofSimpleGraph F).IsRegularOfDegree (h - p) ∧ (ofSimpleGraph F).NoOddOverfull (h - p) ∧
      Ready p F ∧ (∀ i < p, ((M i ⊓ F).edgeFinset).card ≤ c₁) ∧
      (p = d ∨ ClusterRefiningCut F U index (h - p) b) := by
  let Valid (p : ℕ) (F : SimpleGraph V) :=
    F ≤ G ∧ (ofSimpleGraph F).IsRegularOfDegree (h - p) ∧ (ofSimpleGraph F).NoOddOverfull (h - p) ∧
      Ready p F ∧ ∀ i < p, ((M i ⊓ F).edgeFinset).card ≤ c₁
  let Stop (p : ℕ) (F : SimpleGraph V) := ClusterRefiningCut F U index (h - p) b
  have hInit : Valid 0 G := ⟨le_rfl,by simpa using hReg,by simpa using hNo,
    hReady,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  have hNext (p : ℕ) (hp : p < d) (F : SimpleGraph V) (hF : Valid p F) (hCut : ¬ Stop p F) :
      ∃ H, Valid (p + 1) H := by
    obtain ⟨hFG,hFR,hFN,hValid,hPrev⟩ := hF
    obtain ⟨H,hSub,hNext,hLoss,hNR,hNN⟩ := hStep p hp F hFG hFR hFN hValid hCut
    refine ⟨H,hSub.trans hFG,hNR,hNN,hNext,?_⟩
    intro i hi
    by_cases he : i = p
    · subst i
      exact hLoss
    · have hLe : M i ⊓ H ≤ M i ⊓ F := inf_le_inf le_rfl hSub
      exact (card_le_card (edgeFinset_mono hLe)).trans (hPrev i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) he))
  obtain ⟨p,hp,F,hF,hEnd⟩ := run_until_stop G d Valid Stop hInit hNext
  obtain ⟨hFG,hFR,hFN,hValid,hPrev⟩ := hF
  exact ⟨p,F,hp,hFG,hFR,hFN,hValid,hPrev,hEnd⟩

/-- A completed phase leaves at most one loss allowance for each
colour in its palette, regardless of which other edges were
deleted while processing those classes. -/
theorem cluster_completed_phase_loss (R F : SimpleGraph V) (d c₁ : ℕ) (M : ℕ → SimpleGraph V)
    (hCover : ∀ x y, R.Adj x y → ∃ i < d, (M i).Adj x y)
    (hLoss : ∀ i < d, ((M i ⊓ F).edgeFinset).card ≤ c₁) :
    ((R ⊓ F).edgeFinset).card ≤ d * c₁ := by
  let A (i : ℕ) := (M i ⊓ F).edgeFinset
  have hCover' : (R ⊓ F).edgeFinset ⊆ (range d).biUnion A := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hxy : R.Adj x y ∧ F.Adj x y := (mem_edgeSet (G := R ⊓ F)).mp (mem_edgeFinset.mp he)
      obtain ⟨i,hi,hm⟩ := hCover x y hxy.1
      exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_edgeFinset.mpr
        ((mem_edgeSet (G := M i ⊓ F)).mpr ⟨hm,hxy.2⟩)⟩
  calc
    _ ≤ ((range d).biUnion A).card := card_le_card hCover'
    _ ≤ ∑ i ∈ range d, (A i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range d, c₁ := sum_le_sum (fun i hi => hLoss i (mem_range.mp hi))
    _ = _ := by simp

end OverfullWork.ChenShan
