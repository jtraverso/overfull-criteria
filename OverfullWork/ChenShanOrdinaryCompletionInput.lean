module

public import OverfullWork.ChenShanOrdinaryCoreLists
public import OverfullWork.ChenShanOrdinaryCompletionSchedule
public import OverfullWork.InternalEdges
public import OverfullWork.CanonicalPairTriangle

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {k : ℕ}

private theorem colour_support_degree {M : MultiGraph V} (C : M.EdgeColoring k)
    (i : Fin k) (v : V) :
    (C.colourGraph i).supportGraph.degree v = (C.colourGraph i).degree v := by
  rw [← degree_ofSimpleGraph, of_supportGraph]
  intro e
  by_cases hv : e.IsDiag
  · rw [(C.colourGraph i).loopless e hv]
    omega
  · induction e using Sym2.inductionOn with
    | hf x y =>
      have hh := C.colourGraph_degree_le_one i x
      have hm := single_le_sum (f := fun f => (C.colourGraph i).mult f)
        (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _, by simp⟩ :
          s(x,y) ∈ univ.filter fun f : Sym2 V => x ∈ f)
      exact hm.trans hh

/-- The internal color classes of a simple graph give the disjoint
simple matchings required by Lemma 5.13. -/
theorem ordinary_internal_matchings {H R : SimpleGraph V} [DecidableRel H.Adj]
    (C : (ofSimpleGraph H).EdgeColoring k) (hSep : Disjoint H R) :
    let M := fun i => (C.colourGraph i).supportGraph
    (Pairwise fun i j => Disjoint (M i) (M j)) ∧ (∀ i, M i ≤ H) ∧
    (∀ i, Disjoint (M i) R) ∧
    (∀ i v, (M i).degree v = (C.colourGraph i).degree v) := by
  intro M
  have hCol (i : Fin k) (x y : V) (h : (M i).Adj x y) :
      0 < C.col s(x,y) i := h
  have hHost (i : Fin k) : M i ≤ H := by
    intro x y h
    by_contra hn
    have hz := C.col_le_mult s(x,y) i
    change C.col s(x,y) i ≤ if s(x,y) ∈ H.edgeSet then 1 else 0 at hz
    rw [ite_eq_right (by simpa using hn)] at hz
    exact Nat.not_lt_zero _ ((hCol i x y h).trans_le hz)
  refine ⟨?_,hHost,fun i => hSep.mono_left (hHost i),colour_support_degree C⟩
  intro i j hij
  apply SimpleGraph.disjoint_left.mpr
  intro x y hi hj
  have hs := C.sum_col s(x,y)
  change (∑ c, C.col s(x,y) c) = if s(x,y) ∈ H.edgeSet then 1 else 0 at hs
  rw [ite_eq_left (by simpa using hHost i hi)] at hs
  have hTwo := sum_le_sum_of_subset_of_nonneg
    (subset_univ ({i,j} : Finset (Fin k))) (f := fun c => C.col s(x,y) c)
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hij,hs] at hTwo
  have h₁ := hCol i x y hi
  have h₂ := hCol j x y hj
  omega

/-- Every edge of the internal graph has its unique color in the
selected palette. -/
theorem ordinary_internal_matchings_cover {H : SimpleGraph V} [DecidableRel H.Adj]
    (C : (ofSimpleGraph H).EdgeColoring k) (palette : Finset (Fin k))
    (hZero : ∀ i ∉ palette, C.colourMass i = 0) :
    let e : Fin palette.card ≃ ↥palette :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe palette)).symm
    (⨆ i : Fin palette.card, (C.colourGraph (e i).val).supportGraph) = H := by
  intro e
  ext x y
  rw [iSup_adj]
  have hSum := C.sum_col s(x,y)
  change (∑ j, C.col s(x,y) j) = if H.Adj x y then 1 else 0 at hSum
  constructor
  · rintro ⟨i,hi⟩
    have hi' : 0 < C.col s(x,y) (e i).val := hi
    by_contra hn
    rw [ite_eq_right hn] at hSum
    exact (Nat.ne_of_gt hi') (Finset.sum_eq_zero_iff.mp hSum _ (mem_univ _))
  · intro h
    by_contra hn
    have hz (j : Fin k) : C.col s(x,y) j = 0 := by
      by_cases hj : j ∈ palette
      · by_contra hj'
        have hPos := Nat.pos_of_ne_zero hj'
        apply hn
        refine ⟨e.symm ⟨j,hj⟩,?_⟩
        change 0 < C.col s(x,y) (e (e.symm ⟨j,hj⟩)).val
        simpa only [Equiv.apply_symm_apply] using hPos
      · exact Finset.sum_eq_zero_iff.mp (hZero j hj) _ (mem_univ _)
    rw [ite_eq_left h, sum_eq_zero (fun j _ => hz j)] at hSum
    contradiction

/-- The exterior block of any color has even order when the exterior
has even order and every exterior vertex already sees that color. -/
theorem ordinary_exterior_block_even {M : MultiGraph V} (C : M.EdgeColoring k)
    (U : Finset V) (i : Fin k) (hEven : Even Uᶜ.card)
    (hFull : ∀ v ∈ Uᶜ, (C.colourGraph i).degree v = 1) :
    Even (U.filter (fun v => (C.colourGraph i).degree v = 1)).card := by
  have h := sum_add_sum_compl U (fun v => (C.colourGraph i).degree v)
  rw [(C.colourGraph i).sum_degrees_eq_twice_edgeCount] at h
  rw [sum_congr rfl hFull, sum_const, Nat.nsmul_eq_mul, mul_one] at h
  have hCore : (∑ v ∈ U, (C.colourGraph i).degree v) =
      (U.filter (fun v => (C.colourGraph i).degree v = 1)).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro v _
    have hb := C.colourGraph_degree_le_one i v
    split_ifs <;> omega
  rw [hCore] at h
  obtain ⟨a,ha⟩ := hEven
  use (U.filter (fun v => (C.colourGraph i).degree v = 1)).card / 2
  omega

omit [DecidableEq V] in
/-- Extract the blocks on the embedded ordinary core from an equitable
coloring of the exterior. All vertices outside the embedding see
every color, so an even core in an even host gives even blocks. -/
theorem ordinary_embedded_exterior_blocks {W : Type*} [Fintype W] [DecidableEq W]
    (emb : V ↪ W) {G : MultiGraph W} (B : G.EdgeColoring k) (a : ℕ)
    (hEvenCore : Even (Fintype.card V)) (hEvenHost : Even (Fintype.card W))
    (hEq : B.IsEquitable) (hCore : ∀ v, G.degree (emb v) ≤ a)
    (hExt : ∀ w ∉ Set.range emb, G.degree w = k) :
    let X := fun i : Fin k => univ.filter (fun v => (B.colourGraph i).degree (emb v) = 1)
    (∀ i, Even (X i).card ∧ k*(X i).card ≤ Fintype.card V*a + 2*k) ∧
      ∀ i w, w ∉ Set.range emb → (B.colourGraph i).degree w = 1 := by
  intro X
  let U := (univ : Finset V).map emb
  have hU (w : W) : w ∈ U ↔ w ∈ Set.range emb := by simp [U]
  have hUCard : U.card = Fintype.card V := by simp [U]
  have hUCompl : Even Uᶜ.card := by
    rw [card_compl,hUCard]
    obtain ⟨x,hx⟩ := hEvenHost
    obtain ⟨y,hy⟩ := hEvenCore
    exact ⟨x-y,by omega⟩
  have hExtReg (w : W) (hw : w ∈ Uᶜ) : G.degree w = k :=
    hExt w (fun hw' => (mem_compl.mp hw) ((hU w).mpr hw'))
  have hFull (i : Fin k) (w : W) (hw : w ∈ Uᶜ) : (B.colourGraph i).degree w = 1 := by
    have hs : (∑ j : Fin k, (B.colourGraph j).degree w) = ∑ _j : Fin k, (1:ℕ) := by
      rw [B.sum_colour_degree,hExtReg w hw]
      simp
    exact (sum_eq_sum_iff_of_le (fun j _ => B.colourGraph_degree_le_one j w)).mp hs i (mem_univ _)
  refine ⟨?_,fun i w hw => hFull i w (mem_compl.mpr (fun hz => hw ((hU w).mp hz)))⟩
  intro i
  have hMap : (X i).map emb = U.filter (fun w => (B.colourGraph i).degree w = 1) := by
    ext w
    simp only [U,X,mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,rfl⟩,hv⟩
    · rintro ⟨⟨v,rfl⟩,hv⟩
      exact ⟨v,hv,rfl⟩
  have hEven := ordinary_exterior_block_even B U i hUCompl (hFull i)
  have hBlock := exterior_block_budget_of_equitable B hEq U a
    (fun w hw => by obtain ⟨v,rfl⟩ := (hU w).mp hw; exact hCore v) hExtReg i
  rw [← hMap,card_map] at hEven hBlock
  rw [hUCard] at hBlock
  exact ⟨hEven,hBlock⟩

/-- Apply Lemma 5.13 to the balanced coloring from the first two
steps of Lemma 5.15. Both deficit budgets are expressed using the
internal degree deficit and the exterior block size. -/
theorem exists_ordinary_completion_of_balanced_colouring
    (b ζ ν τ : ℝ) (hb : 0 < b) (hζ : 0 < ζ) (hν : 0 < ν) (hντ : ν ≤ τ)
    (hτ : 0 < τ) (hτCap : τ ≤ 1/32) (hτDegree : τ ≤ ζ/384)
    (μ : ℝ) (hμ : 0 < μ) (hμν : μ ≤ ν/2) :
    ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {k : ℕ}
        (H R : SimpleGraph V) [DecidableRel H.Adj]
        (palette : Finset (Fin k)) (C : (ofSimpleGraph H).EdgeColoring k)
        (X : Fin k → Finset V) (d f : ℕ),
      let n := Fintype.card V
      let r := palette.card
      let e : Fin r ≃ ↥palette := (Fintype.equivFinOfCardEq (Fintype.card_coe palette)).symm
      let M := fun i : Fin r => (C.colourGraph (e i).val).supportGraph
      N₀ ≤ n → (r:ℝ) ≤ b*n → ExpandsInside R ν τ univ →
      (∀ v, ζ*(n:ℝ) ≤ R.degree v) → Disjoint H R → Even n →
      AvoidsColourBlocks C X → (∀ i ∈ palette, Even (X i).card) →
      (∀ i ∈ palette, (X i).card ≤ f) →
      (∀ i ∉ palette, C.colourMass i = 0) →
      (∀ v, r ≤ H.degree v + d) →
      (∀ i ∈ palette, ∀ j ∈ palette,
        C.colourMass i ≤ C.colourMass j + (X j).card + 1) →
      (f:ℝ) ≤ δ*n → (d:ℝ) ≤ δ*n →
      (n:ℝ)*d + (r:ℝ)*(2*(f+1)) ≤ (r:ℝ)*(δ*n) →
      ∃ P : Fin r → SimpleGraph V,
        (Pairwise fun i j => Disjoint (P i) (P j)) ∧
        (∀ i, P i ≤ M i ⊔ R) ∧
        (∀ i v, (P i).degree v = if v ∈ X (e i).val then 0 else 1) ∧
        (∀ v, ((⨆ i, R ⊓ P i).degree v:ℝ) ≤ μ*n) ∧
        (∀ v, ((⨆ i, M i \ P i).degree v:ℝ) ≤ μ*n) := by
  obtain ⟨δ,N₀,hδ,hComplete⟩ := exists_ordinary_exterior_matching_completions.{u}
    b ζ ν τ hb hζ hν hντ hτ hτCap hτDegree μ hμ hμν
  refine ⟨δ,N₀,hδ,?_⟩
  intro V _ _ k H R _ palette C X d f n r e M hN hr hRob hMin hSep hEven hAvoid
    hParity hBlocks hZero hDegree hBal hF hD hScale
  obtain ⟨hDis,_,hRes,hDeg⟩ := ordinary_internal_matchings C hSep
  have hMDeg (i : Fin r) (v : V) : (M i).degree v = (C.colourGraph (e i).val).degree v :=
    hDeg _ _
  obtain ⟨hMissingVertices,hMissingColours⟩ := ordinary_core_balanced_deficits C palette d f hZero
    (fun v => by rw [degree_ofSimpleGraph]; exact hDegree v)
    (fun i hi j hj => (hBal i hi j hj).trans (by have h := hBlocks j hj; omega))
  refine (hComplete R r M (fun i => X (e i).val) hN hr ?_ hMin
    (fun _ _ hij => hDis (fun heq => hij (e.injective (Subtype.ext heq))))
    (fun i => hRes (e i).val)
    (fun i v => (hMDeg i v).trans_le (C.colourGraph_degree_le_one _ _))
    (fun i v hv => (hMDeg i v).trans (hAvoid _ _ hv)) ?_ ?_ ?_ ?_).imp ?_
  · convert hRob
  · intro i
    let S := X (e i).val
    have hEvenComplement : Even (Fintype.card ↥((S : Set V)ᶜ)) := by
      have hcCard : Fintype.card ↥((S : Set V)ᶜ) = Sᶜ.card :=
        Fintype.card_of_subtype (p := fun v => v ∈ ((S : Set V)ᶜ)) Sᶜ
          (fun v => by simp only [mem_compl, Set.mem_compl_iff, mem_coe])
      rw [hcCard,card_compl]
      have hCard := card_le_univ S
      obtain ⟨a,ha⟩ := hEven
      obtain ⟨c,hc⟩ := hParity (e i).val (e i).property
      dsimp [n] at ha
      refine ⟨(Fintype.card V - S.card)/2,?_⟩
      change S.card = c+c at hc
      omega
    convert hEvenComplement
  · intro i
    exact (by exact_mod_cast hBlocks (e i).val (e i).property :
      ((X (e i).val).card:ℝ) ≤ f).trans hF
  · intro i
    have hSubset : (univ.filter fun v => v ∉ X (e i).val ∧ (M i).degree v = 0) ⊆
        univ.filter fun v => (C.colourGraph (e i).val).degree v = 0 := by
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _, (hMDeg i v).symm.trans (mem_filter.mp hv).2.2⟩
    apply (show (_ : ℝ) ≤ ((univ.filter fun v => (C.colourGraph (e i).val).degree v = 0).card:ℝ)
      by
        apply Nat.cast_le.mpr
        convert card_le_card hSubset).trans
    apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ) by
      exact_mod_cast card_pos.mpr ⟨(e i).val,(e i).property⟩)
    exact (by exact_mod_cast hMissingVertices (e i).val (e i).property :
      (r:ℝ)*((univ.filter fun v => (C.colourGraph (e i).val).degree v = 0).card:ℝ) ≤
        (n:ℝ)*d + (r:ℝ)*(2*(f+1))).trans hScale
  · intro v
    have hCount : (univ.filter (fun i : Fin r => v ∈
        univ.filter fun w => w ∉ X (e i).val ∧ (M i).degree w = 0)).card ≤
        (palette.filter (fun i => (C.colourGraph i).degree v = 0)).card := by
      apply card_le_card_of_injOn (fun i : Fin r => (e i).val)
      · intro i hi
        refine mem_filter.mpr ⟨(e i).property,?_⟩
        exact (hMDeg i v).symm.trans (mem_filter.mp ((mem_filter.mp hi).2)).2.2
      · intro i _ j _ hij
        exact e.injective (Subtype.ext hij)
    apply le_trans _ hD
    apply Nat.cast_le.mpr
    convert hCount.trans (hMissingColours v)
  · intro P hP
    obtain ⟨hPdis,hHost,hPCover,hReserve,hReleased⟩ := hP
    refine ⟨hPdis,hHost,?_,hReserve,hReleased⟩
    intro i v
    by_cases hv : v ∈ X (e i).val <;> simpa only [hv,ite_true,ite_false] using hPCover i v

/-- Combine the completed internal matching with its original
exterior color class. The two parts cover complementary vertices. -/
theorem ordinary_completed_colour_degree {W : Type*} [Fintype W] [DecidableEq W]
    (emb : V ↪ W) (P : SimpleGraph V) (E : MultiGraph W) (X : Finset V)
    (hP : ∀ v, P.degree v = if v ∈ X then 0 else 1)
    (hE : ∀ v, E.degree (emb v) = if v ∈ X then 1 else 0)
    (hOutside : ∀ w ∉ Set.range emb, E.degree w = 1) :
    (E.addCopies (ofSimpleGraph (P.map emb))).IsRegularOfDegree 1 := by
  intro w
  rw [degree_addCopies, degree_ofSimpleGraph]
  by_cases hw : w ∈ Set.range emb
  · obtain ⟨v,rfl⟩ := hw
    rw [P.degree_map_apply emb, hP v, hE v]
    split_ifs <;> rfl
  · rw [hOutside w hw, (degree_eq_zero_iff_notMem_support _ w).mpr ?_, add_zero]
    rw [support_map]
    exact fun ⟨v,_,hev⟩ => hw ⟨v,hev⟩

/-- The selected completed colors constitute a regular colored
subgraph. A verified multiplicity bound gives the regular residual
to which Theorem 5.1 is applied. -/
theorem ordinary_remove_completed_colours {W : Type*} [Fintype W] [DecidableEq W]
    (G : MultiGraph W) (k r : ℕ) (E : Fin r → MultiGraph W)
    (hG : G.IsRegularOfDegree k) (hE : ∀ i, (E i).IsRegularOfDegree 1)
    (hCopies : ∀ f, (∑ i, (E i).mult f) ≤ G.mult f) :
    let F := CanonicalPairTriangle.sumCopies univ E
    (∃ C : F.EdgeColoring r, C.IsFactorization) ∧
      (G.subtractCopies F).IsRegularOfDegree (k-r) := by
  intro F
  have hF : F.IsRegularOfDegree r := by
    intro v
    change (CanonicalPairTriangle.sumCopies univ E).degree v = r
    rw [CanonicalPairTriangle.degree_sumCopies]
    calc
      (∑ i : Fin r, (E i).degree v) = ∑ _i : Fin r, (1:ℕ) :=
        sum_congr rfl (fun i _ => hE i v)
      _ = r := by simp
  let C : F.EdgeColoring r :=
    { col := fun f i => (E i).mult f
      sum_col := fun _ => rfl
      proper := fun v i => (hE i v).le }
  exact ⟨⟨C,C.isFactorization_of_regular hF⟩,regular_subtract G F hCopies hG hF⟩

omit [DecidableEq V] in
/-- The chosen exterior classes retain their original copies. The
completed internal matchings use at most one copy of each internal
edge because they are pairwise edge-disjoint. -/
theorem ordinary_completed_colours_fit {W : Type*} [Fintype W] [DecidableEq W]
    (emb : V ↪ W) (H : SimpleGraph W) [DecidableRel H.Adj] {G : MultiGraph W}
    (B : G.EdgeColoring k) {r : ℕ} (c : Fin r ↪ Fin k) (P : Fin r → SimpleGraph V)
    (hDis : Pairwise fun i j => Disjoint (P i) (P j))
    (hH : ∀ i, (P i).map emb ≤ H) (f : Sym2 W) :
    (∑ i, ((B.colourGraph (c i)).addCopies (ofSimpleGraph ((P i).map emb))).mult f) ≤
      (G.addCopies (ofSimpleGraph H)).mult f := by
  change (∑ i, ((B.colourGraph (c i)).mult f + (ofSimpleGraph ((P i).map emb)).mult f)) ≤
    G.mult f + (ofSimpleGraph H).mult f
  rw [sum_add_distrib]
  apply Nat.add_le_add
  · change (∑ i, B.col f (c i)) ≤ G.mult f
    rw [← sum_map univ c (fun j => B.col f j), ← B.sum_col f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  · induction f using Sym2.inductionOn with
    | hf x y =>
      simp only [ofSimpleGraph, mem_edgeSet]
      by_cases hxy : H.Adj x y
      · rw [ite_eq_left hxy]
        apply sum_le_one_iff.mpr
        intro i j _ _ hi hj
        have hi' : ((P i).map emb).Adj x y := by
          by_contra h
          rw [ite_eq_right h] at hi
          omega
        have hj' : ((P j).map emb).Adj x y := by
          by_contra h
          rw [ite_eq_right h] at hj
          omega
        refine ⟨?_,by rw [ite_eq_left hi']⟩
        by_contra hij
        obtain ⟨_,u,v,huv,rfl,rfl⟩ := hi'
        have hv := map_adj_apply.mp hj'
        exact SimpleGraph.disjoint_left.mp (hDis hij) u v huv hv
      · rw [ite_eq_right hxy]
        exact (sum_eq_zero (fun i _ => ite_eq_right (fun h => hxy (hH i h)))).le

/-- Glue each selected color to its fixed exterior copies and
remove the resulting perfect matchings from the original multigraph. -/
theorem ordinary_remove_selected_colours {W : Type*} [Fintype W] [DecidableEq W]
    (emb : V ↪ W) (H : SimpleGraph W) [DecidableRel H.Adj] {G : MultiGraph W}
    (B : G.EdgeColoring k) {r : ℕ} (c : Fin r ↪ Fin k) (P : Fin r → SimpleGraph V)
    (hReg : (G.addCopies (ofSimpleGraph H)).IsRegularOfDegree k)
    (hDis : Pairwise fun i j => Disjoint (P i) (P j))
    (hH : ∀ i, (P i).map emb ≤ H)
    (hCover : ∀ i v, (P i).degree v =
      if (B.colourGraph (c i)).degree (emb v) = 1 then 0 else 1)
    (hExt : ∀ i w, w ∉ Set.range emb → (B.colourGraph (c i)).degree w = 1) :
    let E := fun i => (B.colourGraph (c i)).addCopies (ofSimpleGraph ((P i).map emb))
    let F := CanonicalPairTriangle.sumCopies univ E
    (∀ f, F.mult f ≤ (G.addCopies (ofSimpleGraph H)).mult f) ∧
      (∃ C : F.EdgeColoring r, C.IsFactorization) ∧
      ((G.addCopies (ofSimpleGraph H)).subtractCopies F).IsRegularOfDegree (k-r) := by
  intro E F
  have hFits := ordinary_completed_colours_fit emb H B c P hDis hH
  refine ⟨hFits,ordinary_remove_completed_colours _ k r E hReg ?_ hFits⟩
  intro i
  let X : Finset V := univ.filter (fun v => (B.colourGraph (c i)).degree (emb v) = 1)
  apply ordinary_completed_colour_degree emb (P i) (B.colourGraph (c i)) X
  · intro v
    simpa only [X,mem_filter,mem_univ,true_and] using hCover i v
  · intro v
    simp only [X,mem_filter,mem_univ,true_and]
    have h := B.colourGraph_degree_le_one (c i) (emb v)
    split_ifs <;> omega
  · exact hExt i

end OverfullWork.ChenShan
