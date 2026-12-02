module

public import OverfullWork.ChenShanOrdinaryCompletionResidue
public import OverfullWork.ChenShanBipartiteFactorization

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS PrunedCore RobustExpansion
  DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v

variable {W : Type u} {V : Type v} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]

/-- Code the two shores of the balanced cut by their membership in `A`. -/
noncomputable def ordinaryCutSide (A : Finset W) (w : W) : Bool :=
  decide (w ∉ A)

private theorem ordinary_cut_finset (A : Finset W) (b : Bool) :
    univ.filter (fun w => ordinaryCutSide A w = b) = if b then Aᶜ else A := by
  cases b <;> ext w <;> simp [ordinaryCutSide]

private theorem ordinary_cut_card (A : Finset W) (m : ℕ)
    (hA : A.card = m) (hB : Aᶜ.card = m) (b : Bool) :
    Fintype.card (Side (ordinaryCutSide A) b) = m := by
  change Fintype.card {w // ordinaryCutSide A w = b} = m
  rw [Fintype.card_subtype, ordinary_cut_finset]
  cases b <;> simp [hA,hB]

omit [Fintype V] [DecidableEq V] in
/-- On equal shores the normalization by the sum of their orders in
`ExpandsAcross` becomes the normalization by one shore in Theorem 5.1.
Taking ceilings gives exactly its integer expansion condition. -/
private theorem ordinary_crossing_expansion_for_factorization
    (J : SimpleGraph W) [DecidableRel J.Adj] (emb : W ↪ V) (A : Finset W) (m : ℕ)
    (ν τ : ℝ) (hA : A.card = m) (hB : Aᶜ.card = m) (hν : 0 ≤ ν)
    (hAB : ExpandsAcross J (ν/2) τ A Aᶜ) (hBA : ExpandsAcross J (ν/2) τ Aᶜ A) :
    BipartiteExpandsAt ⟨fun x y => (J.map emb).Adj (emb x) (emb y)⟩
      (ordinaryCutSide A) ⌈ν*(m:ℝ)⌉₊ ⌈τ*(m:ℝ)⌉₊ := by
  let shore : Bool → Finset W := fun b => if b then Aᶜ else A
  let D : Digraph W := ⟨fun x y => (J.map emb).Adj (emb x) (emb y)⟩
  intro b S hS hlo hhi
  have hSides (b : Bool) : (shore b).card = m := by cases b <;> simp [shore,hA,hB]
  have hUnion : shore b ∪ shore (!b) = univ := by
    cases b <;> simp [shore,union_comm Aᶜ A]
  have hSize : Fintype.card W = m+m := by
    simpa only [hA,hB,card_univ] using card_add_card_compl A |>.symm
  have hSub : S ⊆ shore b := by
    change S ⊆ (if b then Aᶜ else A)
    rw [← ordinary_cut_finset]
    exact fun w hw => mem_filter.mpr ⟨mem_univ _,hS w hw⟩
  have hLow : τ*(m:ℝ) ≤ S.card := (Nat.le_ceil _).trans (by exact_mod_cast hlo)
  have hHigh : (S.card:ℝ) ≤ (1-τ)*(m:ℝ) := by
    rw [ordinary_cut_card A m hA hB] at hhi
    have hhi' : (S.card:ℝ)+(⌈τ*(m:ℝ)⌉₊:ℝ) ≤ m := by exact_mod_cast hhi
    linarith only [hhi',Nat.le_ceil (τ*(m:ℝ))]
  have hExp : ExpandsAcross J (ν/2) τ (shore b) (shore (!b)) := by
    cases b
    · exact hAB
    · exact hBA
  have hRob := hExp S hSub (by simpa only [hSides] using hLow)
    (by simpa only [hSides] using hHigh)
  let T := robustNeighbourhoodIn J (ν/2) (shore b ∪ shore (!b)) S ∩ shore (!b)
  have hScale : (ν/2)*((shore b ∪ shore (!b)).card:ℝ) = ν*(m:ℝ) := by
    rw [hUnion,card_univ,hSize,Nat.cast_add]
    ring
  have hCount (w : W) : inNeighbours D S w = neighboursIn J S w := by
    rw [neighboursIn_eq_filter_card]
    unfold inNeighbours
    congr 1
    ext z
    simp only [mem_filter]
    exact and_congr_right (fun _ => map_adj_apply.trans (J.adj_comm z w))
  have hST : T ⊆ DirectedRobustExpansion.neighbourhood D ⌈ν*(m:ℝ)⌉₊ S := by
    intro w hw
    have hn := (mem_filter.mp (mem_inter.mp hw).1).2
    rw [hScale,← hCount] at hn
    exact mem_filter.mpr ⟨mem_univ _,Nat.ceil_le.mpr hn⟩
  have hRob' : (S.card:ℝ) + ν*(m:ℝ) ≤ T.card := by
    simpa only [T,hScale] using hRob
  have hSle : S.card ≤ T.card := by
    have hNonneg : 0 ≤ ν*(m:ℝ) := mul_nonneg hν (Nat.cast_nonneg m)
    exact_mod_cast (show (S.card:ℝ) ≤ (T.card:ℝ) by linarith only [hRob',hNonneg])
  have hCeil : ⌈ν*(m:ℝ)⌉₊ ≤ T.card-S.card := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hSle]
    linarith only [hRob']
  exact (by omega : S.card + ⌈ν*(m:ℝ)⌉₊ ≤ T.card).trans (card_le_card hST)

/-- The balanced residual cut, its degree bound and its exterior
coloring give the full host for Theorem 5.1 on the original vertices. -/
theorem ordinary_residual_bipartite_host
    (emb : W ↪ V) (J : SimpleGraph W) [DecidableRel J.Adj]
    (E : MultiGraph V) (A : Finset W) (m k a : ℕ) (ν τ : ℝ)
    (hA : A.card = m) (hB : Aᶜ.card = m) (hν : 0 ≤ ν)
    (hCross : ∀ x y, J.Adj x y → (x ∈ A ∧ y ∈ Aᶜ) ∨ (x ∈ Aᶜ ∧ y ∈ A))
    (hAB : ExpandsAcross J (ν/2) τ A Aᶜ) (hBA : ExpandsAcross J (ν/2) τ Aᶜ A)
    (hEven : Even (Fintype.card V))
    (hRegular : (E.addCopies (ofSimpleGraph (J.map emb))).IsRegularOfDegree k)
    (hDegree : ∀ w, k-a ≤ J.degree w)
    (hColour : Nonempty (E.EdgeColoring k)) :
    BipartiteFactorizationHost emb (J.map emb) E (ordinaryCutSide A) m k a ν τ := by
  refine ⟨ordinary_cut_card A m hA hB,?_,
    ordinary_crossing_expansion_for_factorization J emb A m ν τ hA hB hν hAB hBA,
    hEven,?_,?_,?_⟩
  · intro x y hxy
    obtain ⟨_,w,z,hwz,rfl,rfl⟩ := hxy
    have hMem (b : Bool) {x : W} (hx : x ∈ if b then Aᶜ else A) :
        emb x ∈ bipartiteCoreShore emb (ordinaryCutSide A) b := by
      unfold bipartiteCoreShore
      rw [ordinary_cut_finset]
      exact mem_map.mpr ⟨x,hx,rfl⟩
    rcases hCross w z hwz with h | h
    · exact Or.inl ⟨hMem false h.1,hMem true h.2⟩
    · exact Or.inr ⟨hMem true h.1,hMem false h.2⟩
  · intro w
    convert hRegular w
  · intro w
    rw [J.degree_map_apply emb]
    exact hDegree w
  · convert hColour

/-- Apply Theorem 5.1 to the residual and join its coloring to the
selected factors. The residual degree is the exact palette size
left after removing the selected factors. -/
theorem ordinary_finish_factorization_of_residual
    (α : ℝ) (z : ℕ) (hα : 0 < α) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ ν τ : ℝ, 0 < ν → ν ≤ τ → τ ≤ τ₀ →
    ∃ (ε : ℝ) (m₀ : ℕ), 0 < ε ∧
      ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
        (emb : W ↪ V) (J : SimpleGraph W) [DecidableRel J.Adj]
        (E F G : MultiGraph V) (A : Finset W) (m k r a : ℕ),
        r ≤ k → m₀ ≤ m → α*m ≤ ((k-r:ℕ):ℝ) → (a:ℝ) ≤ ε*m →
        Fintype.card V - Fintype.card W ≤ z →
        A.card = m → Aᶜ.card = m →
        (∀ x y, J.Adj x y → (x ∈ A ∧ y ∈ Aᶜ) ∨ (x ∈ Aᶜ ∧ y ∈ A)) →
        ExpandsAcross J (ν/2) τ A Aᶜ → ExpandsAcross J (ν/2) τ Aᶜ A →
        Even (Fintype.card V) → G.IsRegularOfDegree k →
        (∀ f, F.mult f ≤ G.mult f) → (∃ C : F.EdgeColoring r, C.IsFactorization) →
        G.subtractCopies F = E.addCopies (ofSimpleGraph (J.map emb)) →
        (∀ w, (k-r)-a ≤ J.degree w) → Nonempty (E.EdgeColoring (k-r)) →
        ∃ C : G.EdgeColoring k, C.IsFactorization := by
  obtain ⟨τ₀,hτ₀,hFactor⟩ := theorem51_bipartite_factorization.{u,v} α z hα
  refine ⟨τ₀,hτ₀,?_⟩
  intro ν τ hν hντ hτ
  obtain ⟨ε,m₀,hε,hFinish⟩ := hFactor ν τ hν hντ hτ
  refine ⟨ε,m₀,hε,?_⟩
  intro W V _ _ _ _ emb J _ E F G A m k r a hr hm hDense ha hZ hA hB hCross hAB hBA
    hEven hG hF ⟨C,hC⟩ hEq hDegree hColour
  have hReg : (E.addCopies (ofSimpleGraph (J.map emb))).IsRegularOfDegree (k-r) := by
    rw [← hEq]
    apply regular_subtract G F hF hG
    intro w
    rw [← C.sum_colour_degree]
    have hOne : ∀ i, (C.colourGraph i).degree w = 1 := fun i => hC w i
    simp only [hOne,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_one]
  have hHost := ordinary_residual_bipartite_host emb J E A m (k-r) a ν τ hA hB hν.le
    hCross hAB hBA hEven hReg hDegree hColour
  have hShore : ∀ b, bipartiteCoreShore emb (ordinaryCutSide A) b =
      (if b then Aᶜ else A).map emb := by
    intro b
    unfold bipartiteCoreShore
    rw [ordinary_cut_finset]
  have hCount : (bipartiteCoreShore emb (ordinaryCutSide A) false ∪
      bipartiteCoreShore emb (ordinaryCutSide A) true)ᶜ.card ≤ z := by
    rw [hShore false,hShore true]
    simpa only [Bool.false_eq_true,ite_false,ite_true,← map_union,union_compl,card_compl,card_map,card_univ]
      using hZ
  obtain ⟨D,_⟩ := hFinish emb (J.map emb) E (ordinaryCutSide A) m (k-r) a
    hHost hm hDense ha (by convert hCount)
  rw [← hEq] at D
  have D' : (G.subtractCopies F).EdgeColoring (k-r) := by
    convert D
  have hCombined : Nonempty ((F.addCopies (G.subtractCopies F)).EdgeColoring (r+(k-r))) :=
    ⟨C.addCopies D'⟩
  rw [add_subtract_of_le G F hF,Nat.add_sub_of_le hr] at hCombined
  obtain ⟨K⟩ := hCombined
  exact ⟨K,K.isFactorization_of_regular hG⟩

/-- The palette and equitable exterior estimates in (5.16) give
all three budgets for the matching completion. Here `t` is the
completion tolerance and `δ` is the sampling error chosen after it. -/
theorem ordinary_completion_budgets_of_palette
    (n k r a : ℕ) (α t δ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hδ : 0 < δ) (hMass : 1 ≤ δ*n)
    (hDensity : α*n ≤ (k:ℝ)) (hPalette : α*n ≤ 4*(r:ℝ))
    (ha : (a:ℝ) ≤ δ*n) (hSmall : (42/α+8)*δ ≤ t) :
    ∃ d f : ℕ,
      9*δ*n ≤ (d:ℝ) ∧
      (∀ x : ℕ, k*x ≤ n*a+2*k → x ≤ f) ∧
      (f:ℝ) ≤ t*n ∧ (d:ℝ) ≤ t*n ∧
      (n:ℝ)*d + (r:ℝ)*(2*(f+1)) ≤ (r:ℝ)*(t*n) := by
  let x := δ*(n:ℝ)
  let d := ⌈9*x⌉₊
  let f := ⌈x/α⌉₊+2
  have hx : 1 ≤ x := hMass
  have hxPos : 0 < x := by linarith
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_right hxPos hδ.le
  have hk := (mul_pos hα hn).trans_le hDensity
  have hd₁ : 9*x ≤ (d:ℝ) := Nat.le_ceil _
  have hd₂ : (d:ℝ) ≤ 10*x := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 9*x by positivity)
    dsimp [d]
    linarith only [hx,this]
  have hf₁ : x/α+2 ≤ (f:ℝ) := by
    dsimp [f]
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith only [Nat.le_ceil (x/α)]
  have hf₂ : (f:ℝ) ≤ x/α+3*x := by
    have := Nat.ceil_lt_add_one (show 0 ≤ x/α by positivity)
    dsimp [f]
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith only [hx,this]
  have hf : ∀ q : ℕ, k*q ≤ n*a+2*k → q ≤ f := by
    intro q hq
    have hq' : (k:ℝ)*(q:ℝ) ≤ (n:ℝ)*a+2*(k:ℝ) := by exact_mod_cast hq
    have hDensity' := mul_le_mul_of_nonneg_right hDensity (show 0 ≤ x/α by positivity)
    have hIdentity : α*(n:ℝ)*(x/α) = (n:ℝ)*x := by field_simp
    rw [hIdentity] at hDensity'
    have hN := mul_le_mul_of_nonneg_left ha hn.le
    have hQ : (k:ℝ)*(q:ℝ) ≤ (k:ℝ)*(x/α+2) := by
      dsimp [x] at hDensity'
      linarith only [hq',hDensity',hN]
    exact_mod_cast (le_of_mul_le_mul_left hQ hk).trans hf₁
  have hTol : (42/α+8)*x ≤ t*(n:ℝ) := by
    dsimp [x]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hSmall hn.le
  have h42 : (42/α)*x = 42*(x/α) := by ring
  have hFx : x ≤ x/α := (le_div_iff₀ hα).mpr (by nlinarith only [hαOne,hxPos])
  have hOrder : (n:ℝ) ≤ 4*(r:ℝ)/α := (le_div_iff₀ hα).mpr (by linarith only [hPalette])
  have hScale₁ : (n:ℝ)*(d:ℝ) ≤ (r:ℝ)*(40*(x/α)) := by
    have h' := mul_le_mul hOrder hd₂ (Nat.cast_nonneg d) (by positivity : 0 ≤ 4*(r:ℝ)/α)
    convert h' using 1
    ring
  have hScale₂ : 40*(x/α)+2*((f:ℝ)+1) ≤ t*n := by
    nlinarith only [hf₂,hTol,h42,hx]
  have hFinal := mul_le_mul_of_nonneg_left hScale₂ (Nat.cast_nonneg (α := ℝ) r)
  refine ⟨d,f,by simpa only [x,mul_assoc] using hd₁,hf,?_,?_,?_⟩
  · nlinarith only [hf₂,hTol,h42,hx,hFx]
  · nlinarith only [hd₂,hTol,h42,hFx]
  · linarith only [hScale₁,hFinal]

omit [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V] in
/-- Residual edges on the embedded core are exactly the images of
the residual edges computed before the embedding. This transports the
local degree budget to the same ambient copies used in the factorization. -/
theorem ordinary_map_residual_edges {I : Type*}
    (emb : W ↪ V) (H J : SimpleGraph W) (P : I → SimpleGraph W) :
    let U := ⨆ i, P i
    let U' := ⨆ i, (P i).map emb
    ((H.map emb \ U') \ J.map emb) = ((H \ U) \ J).map emb := by
  intro U U'
  have hMap (G : SimpleGraph W) (u v : W) :
      (G.map emb).Adj (emb u) (emb v) ↔ G.Adj u v := map_adj_apply
  ext x y
  constructor
  · rintro ⟨⟨⟨hne,u,v,huv,rfl,rfl⟩,hp⟩,hj⟩
    refine ⟨hne,u,v,⟨⟨huv,?_⟩,?_⟩,rfl,rfl⟩
    · intro hu
      obtain ⟨i,hi⟩ := iSup_adj.mp hu
      exact hp (iSup_adj.mpr ⟨i,(hMap (P i) u v).mpr hi⟩)
    · exact fun h => hj ((hMap J u v).mpr h)
  · rintro ⟨_,u,v,⟨⟨huv,hp⟩,hj⟩,rfl,rfl⟩
    refine ⟨⟨(hMap H u v).mpr huv,?_⟩,fun h => hj ((hMap J u v).mp h)⟩
    intro hu
    obtain ⟨i,hi⟩ := iSup_adj.mp hu
    exact hp (iSup_adj.mpr ⟨i,(hMap (P i) u v).mp hi⟩)

omit [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V] in
/-- Embedding the core does not identify any of the completed edges. -/
private theorem ordinary_map_matchings_disjoint {I : Type*} (emb : W ↪ V)
    (P : I → SimpleGraph W) (hDis : Pairwise fun i j => Disjoint (P i) (P j)) :
    Pairwise fun i j => Disjoint ((P i).map emb) ((P j).map emb) := by
  intro i j hij
  apply SimpleGraph.disjoint_left.mpr
  rintro x y ⟨_,u,v,huv,rfl,rfl⟩ h
  exact SimpleGraph.disjoint_left.mp (hDis hij) u v huv (map_adj_apply.mp h)

/-- All completed factors and the verified local residual bounds
suffice to factor the original multigraph by Theorem 5.1. -/
theorem ordinary_finish_factorization_of_completed_matchings
    (α : ℝ) (z : ℕ) (hα : 0 < α) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ ν τ : ℝ, 0 < ν → ν ≤ τ → τ ≤ τ₀ →
    ∃ (ε : ℝ) (m₀ : ℕ), 0 < ε ∧
      ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
        (emb : W ↪ V) (H J : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel J.Adj]
        (E : MultiGraph V) (A : Finset W)
        (m k a b : ℕ) (B : E.EdgeColoring k) (S : Finset (Fin k))
        (e : Fin S.card ≃ ↥S) (P : Fin S.card → SimpleGraph W),
        let U := ⨆ i, P i
        let Q := (H \ U) \ J
        let _ : DecidableRel Q.Adj := Classical.decRel _
        m₀ ≤ m → α*m ≤ ((k-S.card:ℕ):ℝ) → ((a+b:ℕ):ℝ) ≤ ε*m →
        2*(a+b-1) < k-S.card → Fintype.card V-Fintype.card W ≤ z →
        A.card = m → Aᶜ.card = m →
        (∀ x y, J.Adj x y → (x ∈ A ∧ y ∈ Aᶜ) ∨ (x ∈ Aᶜ ∧ y ∈ A)) →
        ExpandsAcross J (ν/2) τ A Aᶜ → ExpandsAcross J (ν/2) τ Aᶜ A →
        Even (Fintype.card V) → (E.addCopies (ofSimpleGraph (H.map emb))).IsRegularOfDegree k →
        (Pairwise fun i j => Disjoint (P i) (P j)) → (∀ i, P i ≤ H) → J ≤ H \ U →
        (∀ i v, (P i).degree v =
          if (B.colourGraph (e i).val).degree (emb v) = 1 then 0 else 1) →
        (∀ i w, w ∉ Set.range emb → (B.colourGraph (e i).val).degree w = 1) →
        (∀ w, E.degree (emb w) ≤ a) → (∀ w, Q.degree w ≤ b) →
        ∃ C : (E.addCopies (ofSimpleGraph (H.map emb))).EdgeColoring k, C.IsFactorization := by
  obtain ⟨τ₀,hτ₀,hTheorem⟩ :=
    ordinary_finish_factorization_of_residual.{u,v} α z hα
  refine ⟨τ₀,hτ₀,?_⟩
  intro ν τ hν hντ hτ
  obtain ⟨ε,m₀,hε,hFinish⟩ := hTheorem ν τ hν hντ hτ
  refine ⟨ε,m₀,hε,?_⟩
  intro W V _ _ _ _ emb H J _ _ E A m k a b B S e P U Q _ hm hDense hSmall hSlack hZ hA hB hCross
    hAB hBA hEven hReg hDis hPH hJ hCover hOutside hExterior hInternal
  let c : Fin S.card ↪ Fin k := e.toEmbedding.trans (Function.Embedding.subtype _)
  let P' := fun i => (P i).map emb
  let W' := (univ : Finset W).map emb
  let G := E.addCopies (ofSimpleGraph (H.map emb))
  let F := CanonicalPairTriangle.sumCopies univ
    (fun i => (B.colourGraph (c i)).addCopies (ofSimpleGraph (P' i)))
  have hPH' (i : Fin S.card) : P' i ≤ H.map emb := (map_monotone emb) (hPH i)
  obtain ⟨hFits,hRemoved,hReg'⟩ := ordinary_remove_selected_colours emb (H.map emb) B c P
    hReg hDis hPH' hCover hOutside
  have hJ' : J.map emb ≤ H.map emb \ (⨆ i, P' i) := by
    rintro x y ⟨_,u,v,hu,rfl,rfl⟩
    have h : H.Adj u v ∧ ¬ U.Adj u v := hJ hu
    refine ⟨map_adj_apply.mpr h.1,?_⟩
    intro hu'
    obtain ⟨i,hi⟩ := iSup_adj.mp hu'
    exact h.2 (iSup_adj.mpr ⟨i,map_adj_apply.mp hi⟩)
  have hCoreSupport (v w : V) (h : (H.map emb).Adj v w) : v ∈ W' ∧ w ∈ W' := by
    obtain ⟨_,x,y,_,rfl,rfl⟩ := h
    exact ⟨mem_map.mpr ⟨x,mem_univ _,rfl⟩,mem_map.mpr ⟨y,mem_univ _,rfl⟩⟩
  have hInternal' (v) (hv : v ∈ W') :
      (((H.map emb) \ (⨆ i, P' i)) \ J.map emb).degree v ≤ b := by
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    have hEq := ordinary_map_residual_edges emb H J P
    have hDeg := Q.degree_map_apply emb x
    have hLe : ((H.map emb \ (⨆ i, P' i)) \ J.map emb) ≤ Q.map emb := hEq.le
    exact ((((H.map emb \ (⨆ i, P' i)) \ J.map emb).degree_le_of_le hLe).trans_eq hDeg).trans
      (hInternal x)
  obtain ⟨E',hColour,_,hLower,hAssemble⟩ := ordinary_residual_exterior_colourable B
    (H.map emb) (J.map emb) S e P' W' a b (ordinary_map_matchings_disjoint emb P hDis)
    hPH' hJ' hCoreSupport
    (fun _ hv => by obtain ⟨w,_,rfl⟩ := mem_map.mp hv; exact hExterior w)
    hSlack (by convert hInternal') (by convert hReg' <;> rfl)
  refine hFinish emb J E' F G A m k S.card (a+b) (by simpa using card_le_univ S)
    hm hDense hSmall hZ hA hB hCross hAB hBA hEven hReg hFits hRemoved (by convert hAssemble <;> rfl)
    ?_ hColour
  intro x
  have h := hLower (emb x) (mem_map.mpr ⟨x,mem_univ _,rfl⟩)
  rw [J.degree_map_apply emb] at h
  exact h

end OverfullWork.ChenShan
