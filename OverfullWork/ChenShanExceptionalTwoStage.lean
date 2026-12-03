module

public import OverfullWork.ChenShanExceptionalAbsorption

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] [Nonempty I]

set_option maxHeartbeats 2000000 in
/-- The two absorptions of Proposition 5.26 around the adaptive
deletion phase, with explicit hypotheses for the reserve and cut
scales. The exterior error includes the threshold for the last stars. -/
theorem exists_two_stage_exceptional_absorption (G : SimpleGraph V) (U : I → Finset V)
    (assign : V → I) (c h a t q : ℕ) (ρlo ρhi ε ν ν' τ : ℝ)
    (hlo : 0 < ρlo) (hρ : ρlo ≤ ρhi) (hh : 0 < h)
    (hI : Fintype.card I ≤ 4) (hν : ν' ≤ ν) (hν' : 0 ≤ ν') (hνOne : ν ≤ 1)
    (hτ : 0 ≤ τ) (hτHalf : τ ≤ 1 / 2)
    (hReg : (ofSimpleGraph G).IsRegularOfDegree h) (hNo : (ofSimpleGraph G).NoOddOverfull h)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hCore : ∀ i v, v ∈ U i → (G.neighborFinset v \ U i).card ≤ a)
    (ht : ⌈(c : ℝ) / ρlo⌉₊ ≤ t) (hq : h / 4 ≤ q) :
    let Z : Finset V := (univ.biUnion U)ᶜ
    let d := fun v => (otherCoreNeighbours G U assign v).card
    let A := Z.filter (fun v => (d v : ℝ) < ρlo * h)
    let B := Z.filter (fun v => ρlo * h ≤ d v ∧ (d v : ℝ) < ρhi * h)
    let W := absorbAssignedCores U A assign
    let a₁ := max a (⌈ρlo * h⌉₊ + Z.card)
    (∑ v ∈ Z, d v) ≤ c * h →
    8 * (∑ v ∈ B, d v) ≤ h →
    8 * (⌈(c : ℝ) / ρlo⌉₊ * Z.card) ≤ h →
    (∀ i, 1 ≤ (ν - ν') * (W i).card) →
    (∀ p < h / 4, 1 < h-p ∧ 10 * a₁ ≤ h-p-1 ∧
      ∀ i, τ * (W i).card ≤ ((h-p-1 : ℕ) : ℝ) / 10 ∧
        ((h-p-1 : ℕ) : ℝ) < (ν' * (W i).card)^2) →
    (∀ i, (2 * (t+t+(Fintype.card I-1) : ℕ) : ℝ) ≤ ε * Fintype.card ↥(W i)) →
    (∀ i, (a₁ : ℝ) + 1 ≤ ε * Fintype.card ↥(W i)) →
    (∀ i, 4 * (t : ℝ) ≤ τ * (W i).card ∧ 8 * (t : ℝ) ≤ ν * (W i).card) →
    (∃ R : ∀ i, SimpleGraph ↥(W i),
      ∃ P : ∀ i, OrdinaryReservePrefixSystem (G.induce (W i : Set V)) (R i) ε ν τ q,
        ClusterAdaptivePhaseState W (fun i => G.induce (W i : Set V)) R ε ν τ q 0 a₁ P G) →
    ∃ (F : SimpleGraph V) (k : ℕ), F ≤ G ∧ k ≤ h ∧ 3 * h ≤ 4 * k ∧
      Relation.ReflTransGen ClusterPerfectMatchingDeletion G F ∧
      (ofSimpleGraph F).IsRegularOfDegree k ∧ (ofSimpleGraph F).NoOddOverfull k ∧
      let W' := absorbAssignedCores W B assign
      (Pairwise fun i j => Disjoint (W' i) (W' j)) ∧ (∀ i, U i ⊆ W' i) ∧
      ((univ.biUnion W')ᶜ : Finset V).card ≤ ⌈(c : ℝ) / ρhi⌉₊ ∧
      (∀ i v, v ∈ W' i → (F.neighborFinset v \ W' i).card ≤ max a₁ (11 * 2^(t+4))) ∧
      ∀ i, ExpandsInside (F.induce (W' i : Set V)) (ν/2) (2*τ) univ := by
  intro Z d A B W a₁ hTotal hLight hSmall hSlack hGeo hBudget hRoom hEdit hStart
  have hA : A ⊆ Z := filter_subset _ _
  have hW := absorb_assigned_cores_partition U A assign hDis hA
  obtain ⟨hExc,hB,hFinal,hMass,_⟩ := exceptional_absorption_band_budgets G U assign c h a
    ρlo ρhi hlo hρ hh hDis hCore hTotal hLight hSmall
  obtain ⟨R,P,hState⟩ := hStart
  have hZ (v : V) (hv : v ∈ B) (i : I) : v ∉ W i :=
    fun he => (mem_compl.mp (hB hv)) (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)
  have hStar (v : V) (_ : v ∈ B) (e : Sym2 V) (he : outsideAssignedStar W assign v e) : v ∈ e := by
    obtain ⟨w,_,rfl⟩ := he
    simp
  change 4 * exceptionalStarMass B (outsideAssignedStar W assign) G ≤ h at hMass
  have hMass' : exceptionalStarMass B (outsideAssignedStar W assign) G ≤ h / 4 := by omega
  obtain ⟨F,p,hFG,hp,_,hKeep,hTrace,hFR,hFN,hNext,hCap⟩ :=
    exists_exceptional_star_reduction G W B (outsideAssignedStar W assign)
      h a₁ t (h/4) ε ν ν' τ hI hν hν' hτHalf hReg hNo hW.1 (hExc.trans ht) hZ hStar hMass'
      le_rfl hSlack hGeo (fun i => G.induce (W i : Set V)) R q 0 (by simpa using hq)
      P hState hBudget hRoom
  have hData := hNext.core_expansion_and_exterior (by omega : 0+p ≤ q)
  have hOut (i : I) (v : V) (hv : v ∈ W i) : (F.neighborFinset v \ W i).card ≤ a₁ :=
    (hData i).2 ⟨v,hv⟩
  have hOut' (v : V) (hv : v ∈ B) :
      (F.neighborFinset v \ W (assign v)).card ≤ 11 * 2^(t+4) := by
    rw [← outside_assigned_star_card F W assign v]
    exact hCap v hv
  have hBcard : B.card ≤ t := (card_le_card hB).trans (hExc.trans ht)
  have hBcast : (B.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hBcard
  refine ⟨F,h-p,hFG,Nat.sub_le _ _,hKeep,hTrace,hFR,hFN,
    (absorb_assigned_cores_partition W B assign hW.1 hB).1,
    fun i => (absorb_assigned_cores_subset U A assign i).trans (absorb_assigned_cores_subset W B assign i),
    hFinal,absorb_assigned_cores_exterior F W B assign a₁ (11 * 2^(t+4)) hOut hOut',?_⟩
  intro i
  apply absorb_assigned_cores_expansion F W B assign i ν τ (hν'.trans hν) hνOne hτ hτHalf hW.1 hB
  · exact (hData i).1
  · exact (mul_le_mul_of_nonneg_left hBcast (by norm_num)).trans (hEdit i).1
  · exact (mul_le_mul_of_nonneg_left hBcast (by norm_num)).trans (hEdit i).2

end OverfullWork.ChenShan
