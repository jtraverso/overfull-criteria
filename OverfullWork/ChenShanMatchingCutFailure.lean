module

public import OverfullWork.ChenShanPerfectMatchingDecomposition
public import OverfullWork.ChenShanCompatibleCut
public import OverfullWork.FactorizationAssembly

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

/-- Total weight of an event in the finite matching law. The law is
scaled by the regular degree, so normalization divides this mass
by that degree. -/
noncomputable def matchingEventMass (w : I → ℝ) (E : I → Prop) : ℝ :=
  ∑ i ∈ univ.filter E, w i

private theorem matching_event_mono (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {E F : I → Prop} (h : ∀ i, E i → F i) :
    matchingEventMass w E ≤ matchingEventMass w F := by
  unfold matchingEventMass
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp hi).2⟩
  · exact fun i _ _ => hw i

private theorem matching_event_mul_le_sum (w X : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hX : ∀ i, 0 ≤ X i) (E : I → Prop) (b : ℝ) (hb : ∀ i, E i → b ≤ X i) :
    b * matchingEventMass w E ≤ ∑ i, w i * X i := by
  rw [matchingEventMass,mul_sum]
  calc
    _ ≤ ∑ i ∈ univ.filter E, w i * X i := by
      apply sum_le_sum
      intro i hi
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (hb i (mem_filter.mp hi).2) (hw i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (hw i) (hX i))

private theorem matching_event_union_mass {Q : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T : Finset Q) (E : Q → I → Prop) :
    matchingEventMass w (fun i => ∃ q ∈ T, E q i) ≤
      ∑ q ∈ T, matchingEventMass w (E q) := by
  simp only [matchingEventMass,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  split
  · rename_i h
    obtain ⟨q,hq,hE⟩ := h
    exact (le_of_eq (ite_eq_left hE).symm).trans
      (single_le_sum (f := fun q => if E q i then w i else 0) (fun _ _ => by split; exacts [hw i,le_rfl]) hq)
  · exact sum_nonneg (fun q _ => by split; exacts [hw i,le_rfl])

private theorem matching_event_or_mass (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (E F : I → Prop) :
    matchingEventMass w (fun i => E i ∨ F i) ≤ matchingEventMass w E + matchingEventMass w F := by
  simp only [matchingEventMass,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases he : E i <;> by_cases hf : F i <;> simp [he,hf,hw i]

theorem boundary_matching_cut_eq (M : SimpleGraph V) (S : Finset V) :
    ((M.edgeFinset.filter (boundaryCrosses S)).card) = (ofSimpleGraph M).cutSize S := by
  have hAt (e : Sym2 V) :
      (∑ _i : Unit, if e ∈ M.edgeFinset then (1 : ℝ) else 0) = (ofSimpleGraph M).mult e := by
    by_cases he : e ∈ M.edgeSet <;> simp [ofSimpleGraph,he]
  have hCount := matching_marginals_give_cut_sum (ofSimpleGraph M) (fun _ : Unit => M) (fun _ => 1) hAt S
  simpa only [Fintype.sum_unique,one_mul,Nat.cast_inj] using hCount

private theorem crossing_incidence_sum (G : MultiGraph V) (S : Finset V) :
    (∑ v, crossingIncidence G S v) = 2 * G.cutSize S := by
  rw [← sum_add_sum_compl S (fun v => crossingIncidence G S v)]
  have h₁ : (∑ v ∈ S, crossingIncidence G S v) = G.cutSize S :=
    sum_congr rfl (fun v hv => by simp only [crossingIncidence,ite_eq_left hv])
  have h₂ : (∑ v ∈ Sᶜ, crossingIncidence G S v) = G.cutSize Sᶜ :=
    sum_congr rfl (fun v hv => by simp only [crossingIncidence,ite_eq_right (mem_compl.mp hv),compl_compl])
  rw [h₁,h₂,G.cutSize_compl,two_mul]

/-- The two ways to move one vertex across a cut. -/
noncomputable def toggleCutVertex (S : Finset V) (v : V) : Finset V :=
  if v ∈ S then S.erase v else insert v S

theorem toggle_cut_identity (G : MultiGraph V) {d : ℕ}
    (hReg : G.IsRegularOfDegree d) (S : Finset V) (v : V) :
    G.cutSize (toggleCutVertex S v) + 2 * crossingIncidence G S v = d + G.cutSize S := by
  by_cases hv : v ∈ S
  · simpa only [toggleCutVertex,ite_eq_left hv] using cut_erase_add_twice_crossing G hReg S v hv
  · simpa only [toggleCutVertex,ite_eq_right hv] using cut_insert_add_twice_crossing G hReg S v hv

omit [Fintype V] in
theorem odd_toggle_cut (S : Finset V) (hEven : Even S.card) (v : V) :
    Odd (toggleCutVertex S v).card := by
  obtain ⟨m,hm⟩ := hEven
  by_cases hv : v ∈ S
  · have hpos := card_pos.mpr ⟨v,hv⟩
    rw [toggleCutVertex,ite_eq_left hv,card_erase_of_mem hv]
    exact ⟨m - 1,by omega⟩
  · rw [toggleCutVertex,ite_eq_right hv,card_insert_of_notMem hv]
    exact ⟨m,by omega⟩

private theorem cut_parity_of_odd (G : MultiGraph V) {d : ℕ}
    (hReg : G.IsRegularOfDegree d) (S : Finset V) (hOdd : Odd S.card) :
    G.cutSize S % 2 = d % 2 := by
  obtain ⟨m,hm⟩ := hOdd
  have h := G.regular_cut_identity hReg S
  rw [G.twiceInternal_eq,hm,Nat.mul_add,mul_one,← Nat.mul_assoc,mul_comm d 2,Nat.mul_assoc] at h
  omega

/-- The failure inequality for deleting a perfect matching from a
regular multigraph, written without truncated subtraction. -/
def matchingCutFailure (G : MultiGraph V) (M : SimpleGraph V) (d : ℕ) (S : Finset V) : Prop :=
  G.cutSize S + 1 < d + (ofSimpleGraph M).cutSize S

/-- The arithmetic event is the actual odd-cut failure after removal
whenever the matching is supported by the multigraph. -/
theorem matchingCutFailure_iff_subtract (G : MultiGraph V) (M : SimpleGraph V) (d : ℕ)
    (hd : 0 < d) (hSub : ∀ e, (ofSimpleGraph M).mult e ≤ G.mult e) (S : Finset V) :
    matchingCutFailure G M d S ↔ (G.subtractCopies (ofSimpleGraph M)).cutSize S < d - 1 := by
  have hEq : (G.subtractCopies (ofSimpleGraph M)).cutSize S + (ofSimpleGraph M).cutSize S = G.cutSize S := by
    simp only [cutSize,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    exact Nat.sub_add_cancel (hSub _)
  unfold matchingCutFailure
  omega

private theorem odd_matching_cut_failure_mass
    (G : MultiGraph V) (M : I → SimpleGraph V) (w : I → ℝ) (d : ℕ)
    (hReg : G.IsRegularOfDegree d) (hOddG : ∀ S : Finset V, Odd S.card → d ≤ G.cutSize S)
    (hw : ∀ i, 0 ≤ w i) (hTotal : ∑ i, w i = d)
    (hMatch : ∀ i, (ofSimpleGraph (M i)).IsRegularOfDegree 1)
    (hCut : ∀ S : Finset V, (∑ i, w i * ((ofSimpleGraph (M i)).cutSize S : ℝ)) = G.cutSize S)
    (S : Finset V) (hS : Odd S.card) :
    matchingEventMass w (fun i => matchingCutFailure G (M i) d S) < 1 := by
  let σ := G.cutSize S - d
  have hσ : d + σ = G.cutSize S := Nat.add_sub_of_le (hOddG S hS)
  have hEvenσ : σ % 2 = 0 := by
    have h := cut_parity_of_odd G hReg S hS
    omega
  have hParity (i : I) : (ofSimpleGraph (M i)).cutSize S % 2 = 1 := by
    exact cut_parity_of_odd _ (hMatch i) S hS
  have hMean : (∑ i, w i * (((ofSimpleGraph (M i)).cutSize S : ℝ) - 1)) = σ := by
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib,hCut,hTotal]
    have hh : (d : ℝ) + σ = G.cutSize S := by exact_mod_cast hσ
    linarith only [hh]
  have hB := matching_event_mul_le_sum w (fun i => ((ofSimpleGraph (M i)).cutSize S : ℝ) - 1) hw
    (fun i => sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ (ofSimpleGraph (M i)).cutSize S by
      have := hParity i; omega)))
    (fun i => matchingCutFailure G (M i) d S) ((σ : ℝ) + 2) (fun i hi => by
      have hOdd := hParity i
      unfold matchingCutFailure at hi
      have hNat : σ + 3 ≤ (ofSimpleGraph (M i)).cutSize S := by omega
      have hh : (σ : ℝ) + 3 ≤ (ofSimpleGraph (M i)).cutSize S := by exact_mod_cast hNat
      linarith only [hh])
  rw [hMean] at hB
  by_contra! hn
  have hMul := mul_le_mul_of_nonneg_left hn (show 0 ≤ (σ : ℝ) + 2 by positivity)
  linarith only [hB,hMul]

private theorem even_matching_cut_failure_mass
    (G : MultiGraph V) (M : I → SimpleGraph V) (w : I → ℝ) (d : ℕ)
    (hReg : G.IsRegularOfDegree d) (hOddG : ∀ S : Finset V, Odd S.card → d ≤ G.cutSize S)
    (hw : ∀ i, 0 ≤ w i) (hTotal : ∑ i, w i = d)
    (hMatch : ∀ i, (ofSimpleGraph (M i)).IsRegularOfDegree 1)
    (hCut : ∀ S : Finset V, (∑ i, w i * ((ofSimpleGraph (M i)).cutSize S : ℝ)) = G.cutSize S)
    (S : Finset V) (hS : Even S.card) :
    matchingEventMass w (fun i => ∃ v, matchingCutFailure G (M i) d (toggleCutVertex S v)) ≤ 10 := by
  let b := G.cutSize S
  let c (i : I) := (ofSimpleGraph (M i)).cutSize S
  let heavy := univ.filter (fun v => b < 4 * crossingIncidence G S v)
  let E (v : V) (i : I) := matchingCutFailure G (M i) d (toggleCutVertex S v)
  have hMean : (∑ i, w i * (c i : ℝ)) = b := hCut S
  have hFail (i : I) (v : V) (hv : E v i) :
      b + 2 * crossingIncidence (ofSimpleGraph (M i)) S v < c i + 2 * crossingIncidence G S v := by
    have h₁ := toggle_cut_identity G hReg S v
    have h₂ := toggle_cut_identity _ (hMatch i) S v
    change G.cutSize (toggleCutVertex S v) + 1 < d + (ofSimpleGraph (M i)).cutSize (toggleCutVertex S v) at hv
    change _ + 2 * crossingIncidence G S v = d + b at h₁
    change _ + 2 * crossingIncidence (ofSimpleGraph (M i)) S v = 1 + c i at h₂
    omega
  have hSum : (∑ v, crossingIncidence G S v) = 2 * b := crossing_incidence_sum G S
  by_cases hb : b = 0
  · have hTail : matchingEventMass w (fun i => ∃ v, E v i) ≤ 0 := by
      have hh := matching_event_mul_le_sum w (fun i => (c i : ℝ)) hw (fun i => Nat.cast_nonneg _)
        (fun i => ∃ v, E v i) 1 (fun i ⟨v,hv⟩ => by
          have hInc := single_le_sum (f := fun x => crossingIncidence G S x) (fun _ _ => Nat.zero_le _)
            (mem_univ v)
          have hh := hFail i v hv
          exact_mod_cast (show 1 ≤ c i by omega))
      simpa only [one_mul,hMean,hb,Nat.cast_zero] using hh
    exact hTail.trans (by norm_num)
  have hCard : heavy.card ≤ 8 := by
    have hh : heavy.card * b ≤ 8 * b := by
      calc
        _ = ∑ _v ∈ heavy, b := by simp
        _ ≤ ∑ v ∈ heavy, 4 * crossingIncidence G S v :=
          sum_le_sum (fun v hv => (mem_filter.mp hv).2.le)
        _ ≤ ∑ v, 4 * crossingIncidence G S v :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ = _ := by rw [← mul_sum,hSum]; ring
    exact Nat.le_of_mul_le_mul_right hh (Nat.pos_of_ne_zero hb)
  have hHeavy : matchingEventMass w (fun i => ∃ v ∈ heavy, E v i) ≤ 8 := by
    calc
      _ ≤ ∑ v ∈ heavy, matchingEventMass w (E v) := matching_event_union_mass w hw heavy E
      _ ≤ ∑ _v ∈ heavy, (1 : ℝ) := sum_le_sum (fun v _ =>
        (odd_matching_cut_failure_mass G M w d hReg hOddG hw hTotal hMatch hCut
          (toggleCutVertex S v) (odd_toggle_cut S hS v)).le)
      _ ≤ _ := by simpa using (show (heavy.card : ℝ) ≤ 8 by exact_mod_cast hCard)
  have hLight : matchingEventMass w (fun i => (b : ℝ) / 2 < c i) ≤ 2 := by
    have hh := matching_event_mul_le_sum w (fun i => (c i : ℝ)) hw (fun i => Nat.cast_nonneg _)
      (fun i => (b : ℝ) / 2 < c i) ((b : ℝ) / 2) (fun _ hi => hi.le)
    rw [hMean] at hh
    have hb' : 0 < (b : ℝ) / 2 := by
      have hb'' : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
      positivity
    apply le_of_mul_le_mul_left _ hb'
    linarith only [hh]
  calc
    _ ≤ matchingEventMass w (fun i => (∃ v ∈ heavy, E v i) ∨ (b : ℝ) / 2 < c i) := by
      apply matching_event_mono w hw
      intro i ⟨v,hv⟩
      by_cases hh : v ∈ heavy
      · exact Or.inl ⟨v,hh,hv⟩
      · have hLightV : 4 * crossingIncidence G S v ≤ b := by
          apply Nat.le_of_not_gt
          intro he
          exact hh (mem_filter.mpr ⟨mem_univ _,he⟩)
        have hf := hFail i v hv
        have hNat : b < 2 * c i := by omega
        have hReal : (b : ℝ) < 2 * c i := by exact_mod_cast hNat
        exact Or.inr (by linarith only [hReal])
    _ ≤ _ := (matching_event_or_mass w hw _ _).trans (by linarith only [hHeavy,hLight])

private theorem matching_support_mult_le (G : MultiGraph V) (M : I → SimpleGraph V) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then w i else 0) = G.mult e)
    (i : I) (hi : 0 < w i) (e : Sym2 V) : (ofSimpleGraph (M i)).mult e ≤ G.mult e := by
  change (if e ∈ (M i).edgeSet then 1 else 0) ≤ G.mult e
  split
  · rename_i he
    have hs := single_le_sum (f := fun j => if e ∈ (M j).edgeFinset then w j else 0)
      (fun j _ => by split; exacts [hw j,le_rfl]) (mem_univ i)
    rw [hMarg,ite_eq_left (mem_edgeFinset.mpr he)] at hs
    have hh : (0 : ℝ) < G.mult e := hi.trans_le hs
    exact_mod_cast hh
  · exact Nat.zero_le _

private theorem matching_event_congr_on_support (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {E F : I → Prop} (h : ∀ i, 0 < w i → (E i ↔ F i)) :
    matchingEventMass w E = matchingEventMass w F := by
  simp only [matchingEventMass,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : 0 < w i
  · simp only [h i hi]
  · simp [le_antisymm (le_of_not_gt hi) (hw i)]

set_option maxHeartbeats 550000 in
/-- Lemma 5.21 in the scaled perfect-matching law. An odd cut has
failure mass less than one. All odd cuts obtained by moving a
vertex across the same even cut have combined mass at most ten. -/
theorem lemma521_scaled_matching_cut_failure
    (G : MultiGraph V) (M : I → SimpleGraph V) (w : I → ℝ) (d : ℕ)
    (hd : 0 < d) (hReg : G.IsRegularOfDegree d)
    (hOddG : ∀ S : Finset V, Odd S.card → d ≤ G.cutSize S)
    (hw : ∀ i, 0 ≤ w i) (hTotal : ∑ i, w i = d)
    (hPerfect : ∀ i v, ∃! u, (M i).Adj v u)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then w i else 0) = G.mult e) :
    let fail (S : Finset V) (i : I) := (G.subtractCopies (ofSimpleGraph (M i))).cutSize S < d - 1
    (∀ S : Finset V, Odd S.card → matchingEventMass w (fail S) < 1) ∧
    (∀ S : Finset V, Even S.card →
      matchingEventMass w (fun i => ∃ v, fail (toggleCutVertex S v) i) ≤ 10) ∧
    ∀ T : Finset (Finset V),
      matchingEventMass w (fun i => ∃ S ∈ T,
        (Odd S.card ∧ fail S i) ∨ (Even S.card ∧ ∃ v, fail (toggleCutVertex S v) i)) ≤
      11 * (T.card : ℝ) := by
  intro fail
  have hMatch (i : I) : (ofSimpleGraph (M i)).IsRegularOfDegree 1 :=
    fun v => (degree_ofSimpleGraph (M i) v).trans (degree_one_of_unique_adjacency (M i) (hPerfect i) v)
  have hCut (S : Finset V) : (∑ i, w i * ((ofSimpleGraph (M i)).cutSize S : ℝ)) = G.cutSize S := by
    simpa only [boundary_matching_cut_eq] using matching_marginals_give_cut_sum G M w hMarg S
  have hIff (S : Finset V) (i : I) (hi : 0 < w i) :
      fail S i ↔ matchingCutFailure G (M i) d S :=
    (matchingCutFailure_iff_subtract G (M i) d hd (matching_support_mult_le G M w hw hMarg i hi) S).symm
  have hOdd (S : Finset V) (hS : Odd S.card) : matchingEventMass w (fail S) < 1 := by
    rw [matching_event_congr_on_support w hw (hIff S)]
    exact odd_matching_cut_failure_mass G M w d hReg hOddG hw hTotal hMatch hCut S hS
  have hEven (S : Finset V) (hS : Even S.card) :
      matchingEventMass w (fun i => ∃ v, fail (toggleCutVertex S v) i) ≤ 10 := by
    rw [matching_event_congr_on_support w hw (fun i hi => exists_congr (fun v => hIff _ i hi))]
    exact even_matching_cut_failure_mass G M w d hReg hOddG hw hTotal hMatch hCut S hS
  refine ⟨hOdd,hEven,?_⟩
  intro T
  let E (S : Finset V) (i : I) := (Odd S.card ∧ fail S i) ∨
    (Even S.card ∧ ∃ v, fail (toggleCutVertex S v) i)
  have hOne (S : Finset V) : matchingEventMass w (E S) ≤ 11 := by
    rcases Nat.even_or_odd S.card with hS | hS
    · have hNo := Nat.not_odd_iff_even.mpr hS
      have he := matching_event_mono w hw (E := E S)
        (F := fun i => ∃ v, fail (toggleCutVertex S v) i)
        (fun _ h => h.elim (fun ho => (hNo ho.1).elim) And.right)
      exact he.trans ((hEven S hS).trans (by norm_num))
    · have hNo := Nat.not_even_iff_odd.mpr hS
      have he := matching_event_mono w hw (E := E S) (F := fail S)
        (fun _ h => h.elim And.right (fun hh => (hNo hh.1).elim))
      exact he.trans ((hOdd S hS).le.trans (by norm_num))
  calc
    _ ≤ ∑ S ∈ T, matchingEventMass w (E S) := matching_event_union_mass w hw T E
    _ ≤ ∑ _S ∈ T, (11 : ℝ) := sum_le_sum (fun S _ => hOne S)
    _ = _ := by simp [mul_comm]

/-- Lemma 5.21 with normalized probabilities for the uniform
edge-marginal law, including simultaneous tests of finitely many cuts. -/
theorem lemma521_matching_cut_failure
    (G : MultiGraph V) (M : I → SimpleGraph V) (p : I → ℝ) (d : ℕ)
    (hd : 0 < d) (hReg : G.IsRegularOfDegree d)
    (hOddG : ∀ S : Finset V, Odd S.card → d ≤ G.cutSize S)
    (hp : ∀ i, 0 ≤ p i) (hTotal : ∑ i, p i = 1)
    (hPerfect : ∀ i v, ∃! u, (M i).Adj v u)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then p i else 0) = (G.mult e : ℝ) / d) :
    let fail (S : Finset V) (i : I) := (G.subtractCopies (ofSimpleGraph (M i))).cutSize S < d - 1
    (∀ S : Finset V, Odd S.card → matchingEventMass p (fail S) < 1 / d) ∧
    (∀ S : Finset V, Even S.card →
      matchingEventMass p (fun i => ∃ v, fail (toggleCutVertex S v) i) ≤ 10 / d) ∧
    ∀ T : Finset (Finset V),
      matchingEventMass p (fun i => ∃ S ∈ T,
        (Odd S.card ∧ fail S i) ∨ (Even S.card ∧ ∃ v, fail (toggleCutVertex S v) i)) ≤
      11 * (T.card : ℝ) / d := by
  intro fail
  let w (i : I) := (d : ℝ) * p i
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hW : ∑ i, w i = d := by simp only [w,← mul_sum,hTotal,mul_one]
  have hM (e : Sym2 V) : (∑ i, if e ∈ (M i).edgeFinset then w i else 0) = G.mult e := by
    calc
      _ = (d : ℝ) * ∑ i, if e ∈ (M i).edgeFinset then p i else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        by_cases he : e ∈ (M i).edgeFinset <;> simp [he,w]
      _ = _ := by rw [hMarg,mul_div_cancel₀ _ hd'.ne']
  have hScale (E : I → Prop) : matchingEventMass w E = (d : ℝ) * matchingEventMass p E := by
    simp [matchingEventMass,w,mul_sum]
  obtain ⟨hOdd,hEven,hFamily⟩ := lemma521_scaled_matching_cut_failure G M w d hd hReg hOddG
    (fun i => mul_nonneg hd'.le (hp i)) hW hPerfect hM
  refine ⟨?_,?_,?_⟩
  · intro S hS
    apply (lt_div_iff₀ hd').mpr
    simpa only [hScale,mul_comm (a := (d : ℝ))] using hOdd S hS
  · intro S hS
    apply (le_div_iff₀ hd').mpr
    simpa only [hScale,mul_comm (a := (d : ℝ))] using hEven S hS
  · intro T
    apply (le_div_iff₀ hd').mpr
    simpa only [hScale,mul_comm (a := (d : ℝ))] using hFamily T

set_option maxHeartbeats 550000 in
/-- The sampling step of Lemma 5.23. Select a perfect matching
simultaneously preserving the tested odd cuts and using at most
`q` edges of the prescribed boundary family. -/
theorem exists_matching_preserves_cut_tests_and_limits_boundary
    (G : MultiGraph V) (d : ℕ) (hd : 0 < d) (hReg : G.IsRegularOfDegree d)
    (hOddG : ∀ S : Finset V, Odd S.card → d ≤ G.cutSize S)
    (T : Finset (Finset V)) (P : Sym2 V → Prop) (q : ℕ)
    (hBudget : 11 * (T.card : ℝ) + (∑ e ∈ univ.filter P, (G.mult e : ℝ)) / (q + 1) < d) :
    ∃ M : SimpleGraph V, (∀ v, ∃! u, M.Adj v u) ∧
      (∀ e, (ofSimpleGraph M).mult e ≤ G.mult e) ∧
      (M.edgeFinset.filter P).card ≤ q ∧
      ∀ S ∈ T, (Odd S.card → d - 1 ≤ (G.subtractCopies (ofSimpleGraph M)).cutSize S) ∧
        (Even S.card → ∀ v, d - 1 ≤ (G.subtractCopies (ofSimpleGraph M)).cutSize (toggleCutVertex S v)) := by
  obtain ⟨L,w,hw,hPerfect,hTotal,hMarg⟩ := regular_multigraph_scaled_perfect_matching_law G d hd hReg hOddG
  let M : ↥L → SimpleGraph V := Subtype.val
  let fail (S : Finset V) (i : ↥L) := (G.subtractCopies (ofSimpleGraph (M i))).cutSize S < d - 1
  let E (i : ↥L) := ∃ S ∈ T, (Odd S.card ∧ fail S i) ∨
    (Even S.card ∧ ∃ v, fail (toggleCutVertex S v) i)
  let B (i : ↥L) := q < ((M i).edgeFinset.filter P).card
  have hw' (i : ↥L) : 0 ≤ w i := (hw i).le
  obtain ⟨_,_,hFamily⟩ := lemma521_scaled_matching_cut_failure G M w d hd hReg hOddG hw' hTotal
    hPerfect hMarg
  have hE : matchingEventMass w E ≤ 11 * (T.card : ℝ) := hFamily T
  have hB : matchingEventMass w B ≤ (∑ e ∈ univ.filter P, (G.mult e : ℝ)) / (q + 1) := by
    have h := matching_event_mul_le_sum w (fun i => (((M i).edgeFinset.filter P).card : ℝ))
      hw' (fun _ => Nat.cast_nonneg _) B ((q : ℝ) + 1) (fun i hi => by
        exact_mod_cast (show q + 1 ≤ ((M i).edgeFinset.filter P).card from hi))
    apply (le_div_iff₀ (show 0 < (q : ℝ) + 1 by positivity)).mpr
    simpa only [mul_comm (a := (q : ℝ) + 1),weighted_edge_count M w G hMarg P] using h
  have hSafe : ∃ i, ¬ E i ∧ ¬ B i := by
    by_contra! h
    have hAll : matchingEventMass w (fun i => E i ∨ B i) = d := by
      simp only [matchingEventMass,sum_filter]
      exact (sum_congr rfl (fun i _ => ite_eq_left (or_iff_not_imp_left.mpr (h i)))).trans hTotal
    have hUnion := matching_event_or_mass w hw' E B
    rw [hAll] at hUnion
    linarith only [hBudget,hE,hB,hUnion]
  obtain ⟨i,hCut,hCount⟩ := hSafe
  refine ⟨M i,hPerfect i,matching_support_mult_le G M w hw' hMarg i (hw i),le_of_not_gt hCount,?_⟩
  intro S hS
  exact ⟨fun ho => le_of_not_gt (fun hf => hCut ⟨S,hS,Or.inl ⟨ho,hf⟩⟩),
    fun he v => le_of_not_gt (fun hf => hCut ⟨S,hS,Or.inr ⟨he,v,hf⟩⟩)⟩

/-- The sampling part of Lemma 5.25. The mass of meeting a star is
exactly its edge mass, since each perfect matching uses at most
one of its edges. -/
theorem exists_matching_hits_star_preserves_cut_tests
    (G : MultiGraph V) (d : ℕ) (hd : 0 < d) (hReg : G.IsRegularOfDegree d)
    (hOddG : ∀ S : Finset V, Odd S.card → d ≤ G.cutSize S)
    (T : Finset (Finset V)) (P : Sym2 V → Prop) (v : V) (hStar : ∀ e, P e → v ∈ e)
    (hBudget : 11 * (T.card : ℝ) < ∑ e ∈ univ.filter P, (G.mult e : ℝ)) :
    ∃ M : SimpleGraph V, (∀ v, ∃! u, M.Adj v u) ∧
      (∀ e, (ofSimpleGraph M).mult e ≤ G.mult e) ∧
      (M.edgeFinset.filter P).Nonempty ∧
      ∀ S ∈ T, (Odd S.card → d - 1 ≤ (G.subtractCopies (ofSimpleGraph M)).cutSize S) ∧
        (Even S.card → ∀ w, d - 1 ≤ (G.subtractCopies (ofSimpleGraph M)).cutSize (toggleCutVertex S w)) := by
  obtain ⟨L,w,hw,hPerfect,hTotal,hMarg⟩ := regular_multigraph_scaled_perfect_matching_law G d hd hReg hOddG
  let M : ↥L → SimpleGraph V := Subtype.val
  let fail (S : Finset V) (i : ↥L) := (G.subtractCopies (ofSimpleGraph (M i))).cutSize S < d - 1
  let E (i : ↥L) := ∃ S ∈ T, (Odd S.card ∧ fail S i) ∨
    (Even S.card ∧ ∃ v, fail (toggleCutVertex S v) i)
  let B (i : ↥L) := ((M i).edgeFinset.filter P).Nonempty
  have hw' (i : ↥L) : 0 ≤ w i := (hw i).le
  obtain ⟨_,_,hFamily⟩ := lemma521_scaled_matching_cut_failure G M w d hd hReg hOddG hw' hTotal
    hPerfect hMarg
  have hE : matchingEventMass w E ≤ 11 * (T.card : ℝ) := hFamily T
  have hCard (i : ↥L) : ((M i).edgeFinset.filter P).card ≤ 1 := by
    have hs : (M i).edgeFinset.filter P ⊆ (M i).incidenceFinset v := by
      intro e he
      obtain ⟨hM,hP⟩ := mem_filter.mp he
      exact mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp hM,hStar e hP⟩
    have he := card_incidenceFinset_eq_degree (M i) v
    rw [degree_one_of_unique_adjacency (M i) (hPerfect i) v] at he
    exact (card_le_card hs).trans he.le
  have hMass : matchingEventMass w B = ∑ e ∈ univ.filter P, (G.mult e : ℝ) := by
    rw [← weighted_edge_count M w G hMarg P]
    simp only [matchingEventMass,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : B i
    · have hOne := Nat.le_antisymm (hCard i) (card_pos.mpr hi)
      rw [ite_eq_left hi,hOne,Nat.cast_one,mul_one]
    · have hz : (M i).edgeFinset.filter P = ∅ := by
        by_contra h
        exact hi (nonempty_iff_ne_empty.mpr h)
      rw [ite_eq_right hi,hz,card_empty,Nat.cast_zero,mul_zero]
  have hSafe : ∃ i, B i ∧ ¬ E i := by
    by_contra! h
    have hLe := matching_event_mono w hw' (E := B) (F := E) h
    linarith only [hLe,hMass,hBudget,hE]
  obtain ⟨i,hHit,hCut⟩ := hSafe
  refine ⟨M i,hPerfect i,matching_support_mult_le G M w hw' hMarg i (hw i),hHit,?_⟩
  intro S hS
  exact ⟨fun ho => le_of_not_gt (fun hf => hCut ⟨S,hS,Or.inl ⟨ho,hf⟩⟩),
    fun he v => le_of_not_gt (fun hf => hCut ⟨S,hS,Or.inr ⟨he,v,hf⟩⟩)⟩

/-- The replacement step of Lemma 5.23. Two regular layers of
the same degree with identical crossing copies on a cut have the
same crossing count there and on every one-vertex change. -/
theorem matching_cut_counts_after_replacement
    (M N : MultiGraph V) (d : ℕ) (hM : M.IsRegularOfDegree d) (hN : N.IsRegularOfDegree d)
    (S : Finset V) (hKeep : ∀ x ∈ S, ∀ y ∉ S, M.mult s(x,y) = N.mult s(x,y)) :
    M.cutSize S = N.cutSize S ∧
      ∀ v, M.cutSize (toggleCutVertex S v) = N.cutSize (toggleCutVertex S v) := by
  have hCut : M.cutSize S = N.cutSize S := by
    unfold cutSize
    exact sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => hKeep x hx y (mem_compl.mp hy)))
  refine ⟨hCut,?_⟩
  intro v
  have hAt : crossingIncidence M S v = crossingIncidence N S v := by
    by_cases hv : v ∈ S
    · simp only [crossingIncidence,ite_eq_left hv]
      exact sum_congr rfl (fun y hy => hKeep v hv y (mem_compl.mp hy))
    · simp only [crossingIncidence,ite_eq_right hv]
      apply sum_congr rfl
      intro y hy
      rw [Sym2.eq_swap]
      exact hKeep y hy v hv
  have h₁ := toggle_cut_identity M hM S v
  have h₂ := toggle_cut_identity N hN S v
  rw [hCut,hAt] at h₁
  omega

/-- Subsection 5.3. If a compressed completion introduces no new
crossing edge at a whole cut, the crossing count cannot increase
there or at a one-vertex change of that cut. -/
theorem matching_cut_counts_le_after_compression
    (M N : MultiGraph V) (hM : M.IsRegularOfDegree 1) (hN : N.IsRegularOfDegree 1)
    (S : Finset V) (hKeep : ∀ x ∈ S, ∀ y ∉ S, N.mult s(x,y) ≤ M.mult s(x,y)) :
    N.cutSize S ≤ M.cutSize S ∧
      ∀ v, N.cutSize (toggleCutVertex S v) ≤ M.cutSize (toggleCutVertex S v) := by
  have hCut : N.cutSize S ≤ M.cutSize S := by
    unfold cutSize
    exact sum_le_sum (fun x hx => sum_le_sum (fun y hy => hKeep x hx y (mem_compl.mp hy)))
  refine ⟨hCut,fun v => ?_⟩
  by_cases hEq : N.cutSize S = M.cutSize S
  · have hEach (x : V) (hx : x ∈ S) (y : V) (hy : y ∉ S) :
        M.mult s(x,y) = N.mult s(x,y) := by
      by_contra hn
      have hlt := lt_of_le_of_ne (hKeep x hx y hy) (Ne.symm hn)
      have hRow : ∑ z ∈ Sᶜ, N.mult s(x,z) < ∑ z ∈ Sᶜ, M.mult s(x,z) :=
        sum_lt_sum (fun z hz => hKeep x hx z (mem_compl.mp hz)) ⟨y,mem_compl.mpr hy,hlt⟩
      have hlt' : N.cutSize S < M.cutSize S := by
        unfold cutSize
        exact sum_lt_sum (fun z hz => sum_le_sum (fun w hw => hKeep z hz w (mem_compl.mp hw)))
          ⟨x,hx,hRow⟩
      exact hlt'.ne hEq
    exact ((matching_cut_counts_after_replacement M N 1 hM hN S hEach).2 v).ge
  · have hParityM := M.regular_cut_identity hM S
    have hParityN := N.regular_cut_identity hN S
    rw [M.twiceInternal_eq,one_mul] at hParityM
    rw [N.twiceInternal_eq,one_mul] at hParityN
    have hGap : N.cutSize S + 2 ≤ M.cutSize S := by omega
    have hAtMost : crossingIncidence M S v ≤ 1 := by
      have ha (A : Finset V) : ∑ w ∈ A, M.mult s(v,w) ≤ 1 := by
        apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => Nat.zero_le _))
        rw [← M.degree_eq_sum_mult]
        exact (hM v).le
      unfold crossingIncidence
      split <;> apply ha
    have heM := toggle_cut_identity M hM S v
    have heN := toggle_cut_identity N hN S v
    omega

/-- Transfer the sampled cut tests to the replacement matching.
A failing cut in the new residual lifts to a small original cut
when the replacement matching has bounded crossing count there. -/
theorem matching_replacement_preserves_odd_cuts_of_small_cut_tests
    (G : MultiGraph V) (M N : SimpleGraph V) (d b : ℕ)
    (hd : 0 < d) (T : Finset (Finset V))
    (hM : (ofSimpleGraph M).IsRegularOfDegree 1) (hN : (ofSimpleGraph N).IsRegularOfDegree 1)
    (hSubM : ∀ e, (ofSimpleGraph M).mult e ≤ G.mult e)
    (hSubN : ∀ e, (ofSimpleGraph N).mult e ≤ G.mult e)
    (hKeep : ∀ S ∈ T, ∀ x ∈ S, ∀ y ∉ S, (ofSimpleGraph M).mult s(x,y) = (ofSimpleGraph N).mult s(x,y))
    (hSafe : ∀ S ∈ T,
      (Odd S.card → d - 1 ≤ (G.subtractCopies (ofSimpleGraph M)).cutSize S) ∧
      (Even S.card → ∀ v, d - 1 ≤ (G.subtractCopies (ofSimpleGraph M)).cutSize (toggleCutVertex S v)))
    (hClass : ∀ X : Finset V, Odd X.card → G.cutSize X ≤ d + b →
      X ∈ T ∨ ∃ S ∈ T, Even S.card ∧ ∃ v, X = toggleCutVertex S v)
    (hCap : ∀ X : Finset V, Odd X.card →
      (G.subtractCopies (ofSimpleGraph N)).cutSize X < d - 1 →
      (ofSimpleGraph N).cutSize X ≤ b) :
    ∀ X : Finset V, Odd X.card → d - 1 ≤ (G.subtractCopies (ofSimpleGraph N)).cutSize X := by
  intro X hOdd
  by_contra! hFail
  have hSmall : G.cutSize X ≤ d + b := by
    have hf := (matchingCutFailure_iff_subtract G N d hd hSubN X).mpr hFail
    have hh := hCap X hOdd hFail
    unfold matchingCutFailure at hf
    omega
  have hLift (hCount : (ofSimpleGraph M).cutSize X = (ofSimpleGraph N).cutSize X) :
      (G.subtractCopies (ofSimpleGraph M)).cutSize X < d - 1 := by
    apply (matchingCutFailure_iff_subtract G M d hd hSubM X).mp
    unfold matchingCutFailure
    rw [hCount]
    exact (matchingCutFailure_iff_subtract G N d hd hSubN X).mpr hFail
  rcases hClass X hOdd hSmall with hX | ⟨S,hS,hEven,v,rfl⟩
  · have hh := matching_cut_counts_after_replacement _ _ 1 hM hN X (hKeep X hX)
    exact (not_lt_of_ge ((hSafe X hX).1 hOdd)) (hLift hh.1)
  · have hh := matching_cut_counts_after_replacement _ _ 1 hM hN S (hKeep S hS)
    exact (not_lt_of_ge ((hSafe S hS).2 hEven v)) (hLift (hh.2 v))

end OverfullWork.ChenShan
