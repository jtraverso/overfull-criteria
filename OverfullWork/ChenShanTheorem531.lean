module

public import OverfullWork.ChenShanTerminalFactorization
public import OverfullWork.ChenShanQuarterFromTerminal
public import OverfullWork.CMSOperation41ProjectedLayers

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS PrunedCore
open scoped Classical

universe u

private theorem lemma531_map_univ_subtype {V : Type*} [Fintype V] (S : Finset V) :
    (univ : Finset ↥S).map (Function.Embedding.subtype _) = S := by
  ext v
  simp

set_option maxHeartbeats 1700000 in
set_option linter.style.haveILetI false in
/-- Theorem 5.31, in the regular ordinary-core interface used by the
quarter-density reduction. -/
theorem chen_shan_theorem531 (α ν τ : ℝ) (q : ℕ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hν : 0 < ν) (hτ : 0 < τ) (hτSmall : τ ≤ α/8)
    (hq : q = 3 ∨ q = 4) :
    ∃ ε N, 0 < ε ∧ OrdinaryCoreColouringAt.{u} (· = ·) q α ν τ ε N := by
  let β := α/2048
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβOne : β ≤ 1 := by dsimp [β]; linarith
  let τ₀ := min τ (α/2048)
  have hτ₀ : 0 < τ₀ := lt_min hτ (by positivity)
  let ν₀ := min ν (min τ₀ (α/4*τ₀))
  have hν₀ : 0 < ν₀ := lt_min hν (lt_min hτ₀ (by positivity))
  let initial : ClusterRestartRequest (α/256) :=
    ⟨ν₀,τ₀,hν₀,(min_le_right _ _).trans (min_le_left _ _),by
      have hh := min_le_right τ (α/2048)
      dsimp [τ₀]
      linarith only [hh]⟩
  obtain ⟨μ,σ,hμ,hσ,_,hσSmall,hReduce⟩ :=
    exists_bounded_exception_reduction_from_initial_cores_uniform.{u,u}
      α β 40960020 (by decide) hα hαOne hβ initial
  let window (s : ℕ) := min σ ((β/(3*ordinaryBoundaryPatternBound s))/8)
  have hWindow (s : ℕ) : 0 < window s := by
    have hB : 0 < ordinaryBoundaryPatternBound s := by unfold ordinaryBoundaryPatternBound; positivity
    dsimp [window]
    exact lt_min hσ (by positivity)
  let surplus (s : ℕ) := min μ (min (window s) (β/4*window s))
  have hSur (s : ℕ) : 0 < surplus s :=
    lt_min hμ (lt_min (hWindow s) (mul_pos (by positivity) (hWindow s)))
  have hTerminal (s : ℕ) := lemma531_factor_bounded_cores.{u,u} s β (surplus s) (window s)
    hβ hβOne (hSur s) ((min_le_right _ _).trans (min_le_left _ _)) (min_le_right _ _)
  choose δ N hδ hFactor using hTerminal
  let f (s : ℕ) := min (δ s/4) (1/2)
  have hf (s : ℕ) : 0 < f s := lt_min (div_pos (hδ s) (by norm_num)) (by norm_num)
  obtain ⟨ε₀,N₀,T,hε₀,hReduced⟩ := hReduce f hf
  have hThreshold (s : ℕ) : ∃ K : ℕ, 4/δ s < (K : ℝ) := exists_nat_gt _
  choose K hK using hThreshold
  let B := ∑ s ∈ range (T+1), (N s + K s)
  obtain ⟨N₁,hN₁⟩ := exists_nat_gt (6/α)
  let ε := min ε₀ (α/2)
  refine ⟨ε,max N₁ (max B N₀),lt_min hε₀ (by positivity),?_⟩
  intro V Q _ decV _ G decG U Z k a hOrder hn hk hReg hNo hP hError
  have hDecV : decV = Classical.decEq V := Subsingleton.elim _ _
  subst decV
  have hDecG : decG = Classical.decRel G.Adj := Subsingleton.elim _ _
  subst decG
  letI : DecidableEq V := Classical.decEq V
  letI : DecidableRel G.Adj := Classical.decRel _
  let n := Fintype.card V
  have hN₁' : (6:ℝ)/α < n := hN₁.trans_le (by exact_mod_cast (le_max_left N₁ (max B N₀)).trans hn)
  have hSix : (6:ℝ) < α*n := by
    have h := (div_lt_iff₀ hα).mp hN₁'
    linarith only [h]
  have hnPos : 0 < (n : ℝ) := (div_pos (by norm_num) hα).trans hN₁'
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by exact_mod_cast hnPos)
  have hLo : 3 ≤ Fintype.card Q := by rw [hOrder]; omega
  have hHi : Fintype.card Q ≤ 4 := by rw [hOrder]; omega
  haveI : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  have hkN : k ≤ n := by
    let v : V := Classical.choice inferInstance
    exact (hReg v) ▸ (G.degree_lt_card_verts v).le
  have hRegM : (ofSimpleGraph G).IsRegularOfDegree k := fun v =>
    (degree_ofSimpleGraph G v).trans (hReg v)
  have hNoM : (ofSimpleGraph G).NoOddOverfull k :=
    ((ofSimpleGraph G).noOverfull_iff_odd_bounds k (fun v => (hRegM v).le)).mp hNo
  have hEven : Even n := by
    apply Nat.not_odd_iff_even.mp
    intro hOdd
    have hX : Odd (univ : Finset V).card := by rwa [card_univ]
    have hBad := hNoM univ hX
    have hId := (ofSimpleGraph G).regular_cut_identity hRegM (univ : Finset V)
    rw [show (ofSimpleGraph G).cutSize (univ : Finset V) = 0 by simp [MultiGraph.cutSize],
      add_zero,card_univ] at hId
    change (ofSimpleGraph G).twiceInternal univ = k*n at hId
    have hkPos : 0 < k := by exact_mod_cast (mul_pos hα hnPos).trans_le hk
    rw [card_univ,hId] at hBad
    change k*n ≤ k*(n-1) at hBad
    have hp : 0 < n := by exact_mod_cast hnPos
    rw [Nat.mul_sub_left_distrib,Nat.mul_one] at hBad
    have hh := Nat.le_mul_of_pos_right k hp
    omega
  have hA : (a : ℝ) ≤ ε*n := by linarith only [hError,Nat.cast_nonneg (α := ℝ) Z.card]
  have hZ : (Z.card : ℝ) ≤ ε*n := by linarith only [hError,Nat.cast_nonneg (α := ℝ) a]
  have hZcover : ((univ.biUnion U)ᶜ : Finset V) ⊆ Z := by
    intro v hv
    rcases hP.covers v with hz | ⟨i,hi⟩
    · exact hz
    · exact ((mem_compl.mp hv) (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)).elim
  have hExt (i : Q) (v : ↥(U i)) : (G.neighborFinset v.val \ U i).card ≤ a := by
    have hh := card_sdiff_add_card_inter (G.neighborFinset v.val) (U i)
    have hi := hP.minDegree i v.val v.property
    change k-a ≤ (G.neighborFinset v.val ∩ U i).card at hi
    rw [card_neighborFinset_eq_degree,hReg] at hh
    omega
  have hOldExp (i : Q) : ExpandsInside (G.induce (U i : Set V)) ν τ univ := by
    let emb : ↥(U i) ↪ V := Function.Embedding.subtype _
    apply expandsInside_of_induced_map (G.induce (U i : Set V)) G emb (fun _ _ => Iff.rfl)
    rw [show (univ : Finset ↥(U i)).map emb = U i from lemma531_map_univ_subtype (U i)]
    exact hP.robust i
  have hInitExp (i : Q) : ExpandsInside (G.induce (U i : Set V)) initial.surplus initial.window univ := by
    have hA' := hA.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hnPos.le)
    have hK : α*n/2 ≤ ((k-a : ℕ) : ℝ) := by
      have hh : a ≤ k := by exact_mod_cast (show (a:ℝ) ≤ k by linarith only [hA',hk,show 0 ≤ α*n by positivity])
      rw [Nat.cast_sub hh]
      linarith only [hk,hA']
    apply lemma531_expansion_smaller_window _ (α/2) ν τ ν₀ τ₀ (by positivity)
      (by linarith only [hτSmall]) hν₀ (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)
      (by have hh : ν₀ ≤ α/4*τ₀ := (min_le_right _ _).trans (min_le_right _ _); linarith only [hh])
      ?_ (hOldExp i)
    intro v
    have hh := hP.minDegree i v.val v.property
    let emb : ↥(U i) ↪ V := Function.Embedding.subtype _
    have hi := neighboursIn_map_induced (G.induce (U i : Set V)) G emb (fun _ _ => Iff.rfl) univ v
    rw [show (univ : Finset ↥(U i)).map emb = U i from lemma531_map_univ_subtype (U i)] at hi
    have hDegree : neighboursIn (G.induce (U i : Set V)) univ v = (G.induce (U i : Set V)).degree v := by
      simp [neighboursIn,card_neighborFinset_eq_degree]
    rw [hDegree] at hi
    change neighboursIn G (U i) v.val = (G.induce (U i : Set V)).degree v at hi
    rw [hi] at hh
    have hSize : ((U i).card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast card_le_univ (U i)
    have hBound := mul_le_mul_of_nonneg_left hSize (show 0 ≤ α/2 by positivity)
    change (α/2) * (Fintype.card ↥(U i) : ℝ) ≤ (G.induce (U i : Set V)).degree v
    rw [show Fintype.card ↥(U i) = (U i).card from Fintype.card_coe _]
    have hD : ((k-a : ℕ) : ℝ) ≤ (G.induce (U i : Set V)).degree v := by exact_mod_cast hh
    linarith only [hBound,hD,hK]
  obtain ⟨F,d,s,W,hFG,hd₁,hd₂,hs,hTrace,hFR,hFN,hW,hSize,hExc,hErr,hRob⟩ :=
    hReduced G U k a Z.card (((le_max_right B N₀).trans (le_max_right _ _)).trans hn)
      hk hkN hHi hRegM hNoM hP.separated
      (fun i => by
        have hh := hP.size i
        dsimp [β]
        linarith only [hh,hSix]) (hA.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnPos.le))
      (hZ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnPos.le)) (card_le_card hZcover) hExt hInitExp
  have hN' : B ≤ n := ((le_max_left B N₀).trans (le_max_right _ _)).trans hn
  have hSum : N s + K s ≤ B := by
    unfold B
    exact single_le_sum (fun i _ => Nat.zero_le (N i + K i)) (mem_range.mpr (by omega))
  have hRoom : 4 < δ s*n := by
    have hh := (hK s).trans_le (show (K s : ℝ) ≤ n by exact_mod_cast (by omega : K s ≤ n))
    have hz := (div_lt_iff₀ (hδ s)).mp hh
    linarith only [hz]
  have hdFloor : β*n ≤ (d : ℝ) := by
    have hh : (3:ℝ)*k ≤ 1024*d := by exact_mod_cast hd₂
    dsimp [β]
    linarith only [hh,hk]
  let a' := ⌈f s*(d : ℝ)⌉₊ + 1
  have ha' : (a' : ℝ) ≤ δ s*n := by
    have hdN : (d : ℝ) ≤ n := by exact_mod_cast hd₁.trans hkN
    have hh := mul_le_mul_of_nonneg_left hdN (hf s).le
    have he : f s * (n : ℝ) ≤ δ s/4*n := mul_le_mul_of_nonneg_right (min_le_left _ _) hnPos.le
    have hCeil := Nat.ceil_lt_add_one (mul_nonneg (hf s).le (Nat.cast_nonneg d))
    dsimp [a']
    push_cast
    linarith only [hh,he,hRoom,hCeil]
  have hMin (i : Q) (v : ↥(W i)) :
      d-a' ≤ ((ofSimpleGraph F).supportGraph.induce (W i : Set V)).degree v := by
    let M := (ofSimpleGraph F).supportGraph.induce (W i : Set V)
    have hh := card_sdiff_add_card_inter (F.neighborFinset v.val) (W i)
    have hd' := hFR v.val
    rw [degree_ofSimpleGraph] at hd'
    rw [card_neighborFinset_eq_degree,hd'] at hh
    have hExt' : (F.neighborFinset v.val \ W i).card ≤ a' := by
      have he := (hErr i v.val v.property).trans (Nat.le_ceil _)
      exact (Nat.cast_le.mp he).trans (Nat.le_add_right _ _)
    have hAdj (x y : V) : (ofSimpleGraph F).supportGraph.Adj x y ↔ F.Adj x y := by
      by_cases h : F.Adj x y <;> simp [MultiGraph.supportGraph,MultiGraph.ofSimpleGraph,mem_edgeSet,h]
    have hCard : (F.neighborFinset v.val ∩ W i).card =
        ((ofSimpleGraph F).supportGraph.induce (W i : Set V)).degree v := by
      rw [← card_neighborFinset_eq_degree]
      symm
      apply card_bij (fun w _ => w.val)
      · intro w hw
        exact mem_inter.mpr ⟨(mem_neighborFinset F _ _).mpr ((hAdj _ _).mp (show (ofSimpleGraph F).supportGraph.Adj v.val w.val from (mem_neighborFinset M v w).mp hw)),w.property⟩
      · exact fun _ _ _ _ h => Subtype.ext h
      · intro w hw
        obtain ⟨hW',hW''⟩ := mem_inter.mp hw
        exact ⟨⟨w,hW''⟩,(mem_neighborFinset M v ⟨w,hW''⟩).mpr ((hAdj _ _).mpr ((mem_neighborFinset F _ _).mp hW')),rfl⟩
    rw [← hCard]
    omega
  have hFinalExp (i : Q) :
      ExpandsInside ((ofSimpleGraph F).supportGraph.induce (W i : Set V)) (surplus s) (window s) univ := by
    have he : (ofSimpleGraph F).supportGraph = F := by
      ext x y
      by_cases h : F.Adj x y <;> simp [MultiGraph.supportGraph,MultiGraph.ofSimpleGraph,mem_edgeSet,h]
    let Exp (K : SimpleGraph V) : Prop :=
      @ExpandsInside ↥(W i) _ _ (K.induce (W i : Set V)) (Classical.decRel _)
        (surplus s) (window s) univ
    apply lemma530_expansion_instances
    change Exp (ofSimpleGraph F).supportGraph
    rw [show Exp (ofSimpleGraph F).supportGraph = Exp F from congrArg Exp he]
    apply lemma531_expansion_smaller_window _ (β/2) μ σ (surplus s) (window s)
      (by positivity) (by dsimp [β]; linarith only [hσSmall,hα]) (hSur s) (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _) ?_ ?_ (hRob i)
    · have hh : surplus s ≤ β/4*window s := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [hh]
    · intro v
      have hd' := hFR v.val
      rw [degree_ofSimpleGraph] at hd'
      have hh := card_sdiff_add_card_inter (F.neighborFinset v.val) (W i)
      rw [card_neighborFinset_eq_degree,hd'] at hh
      have hhR : ((F.neighborFinset v.val \ W i).card : ℝ) +
          ((F.neighborFinset v.val ∩ W i).card : ℝ) = d := by exact_mod_cast hh
      have hE := (hErr i v.val v.property).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
      let emb : ↥(W i) ↪ V := Function.Embedding.subtype _
      have hIn := neighboursIn_map_induced (F.induce (W i : Set V)) F emb (fun _ _ => Iff.rfl) univ v
      rw [show (univ : Finset ↥(W i)).map emb = W i from lemma531_map_univ_subtype (W i)] at hIn
      have hDeg : neighboursIn (F.induce (W i : Set V)) univ v = (F.induce (W i : Set V)).degree v := by
        simp [neighboursIn,card_neighborFinset_eq_degree]
      rw [hDeg] at hIn
      change (F.neighborFinset v.val ∩ W i).card = (F.induce (W i : Set V)).degree v at hIn
      have hi : ((W i).card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast card_le_univ (W i)
      have hβn := mul_le_mul_of_nonneg_left hi hβ.le
      change (β/2) * (Fintype.card ↥(W i) : ℝ) ≤ (F.induce (W i : Set V)).degree v
      rw [show Fintype.card ↥(W i) = (W i).card from Fintype.card_coe _,← hIn]
      linarith only [hhR,hE,hdFloor,hβn]
  obtain ⟨C,_⟩ := hFactor s F W d a' (by omega) hEven hdFloor hFR hFN hLo hHi hExc hW hSize
    (by dsimp [a']; omega) ha' hMin (fun i => lemma530_expansion_instances (hFinalExp i))
  obtain ⟨h,hOrig,⟨D⟩⟩ := lemma531_restore_matching_deletions G F hTrace d hFR ⟨C⟩
  let v : V := Classical.choice inferInstance
  have hh : h = k := (hOrig v).symm.trans (hRegM v)
  subst h
  exact CMSTrimmingRound.simple_colourable_of_copy_colouring G D

/-- The asymptotic quarter-density theorem of Chen and Shan. -/
theorem chen_shan_eventually_quarter_overfull (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V →
      (1/4+δ)*(Fintype.card V : ℝ) ≤ G.maxDegree →
      (G.EdgeColorable G.maxDegree ↔ ¬G.HasOverfullSubgraph) := by
  apply eventually_quarter_overfull_of_regular_core_factorization δ (1/1024) hδ
    (by norm_num) (by norm_num)
  intro d ν q hd hν hq
  refine chen_shan_theorem531 d ν (2*(1/1024)) q ?_ ?_ hν (by norm_num) ?_ hq
  all_goals rcases hd with rfl | rfl <;> norm_num

end OverfullWork.ChenShan
