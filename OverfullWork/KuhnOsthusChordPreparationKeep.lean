/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.KuhnOsthusWoundChordRounds

@[expose] public section

/-!
# Prepared chord systems that contain their exceptional pieces

The prepared path systems of one chord round are built as `T i := lift (D i ⊔ M i) ⊔ C i`,
where `C i` is the original exceptional path system assigned to the slot `i`. The statements
`assemble_original_chord_round`, `exists_prepared_chord_systems`, `prepare_original_chord_round`,
`prepare_chord_systems_from_interval_cells` and `prepare_chord_systems_from_wound_factors` only
say that some prepared systems exist. The `_keep` versions below add the conclusion `C i ≤ T i`
(each prepared system contains its own original exceptional system), which is used for the
Hamilton decomposition theorem of Csaba–Kühn–Lo–Osthus–Treglown, Lemma 2.9.4(ii)(b).
The helpers `arc_owners_of_disjoint_sup` and `lifted_arc_owners_of` are public versions of the
private helpers of `KuhnOsthusChordRoundOwners`.
-/

namespace OverfullWork.DirectedRobustExpansion

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open OverfullWork.DirectedDemandHall OverfullWork.InducedDigraphSampling
open scoped Classical

variable {V W J I : Type*}

theorem arc_owners_of_disjoint_sup (A B : Digraph V) (D C : J → Digraph V)
    (hDis : Disjoint A B)
    (hA : ∀ i, D i ≤ A) (hB : ∀ i, C i ≤ B)
    (hDA : ∀ x y, A.Adj x y → ∃! i, (D i).Adj x y)
    (hCB : ∀ x y, B.Adj x y → ∃! i, (C i).Adj x y) :
    (∀ i, D i ⊔ C i ≤ A ⊔ B) ∧ ∀ x y, (A ⊔ B).Adj x y → ∃! i, (D i ⊔ C i).Adj x y := by
  -- an arc lies in at most one of `A`, `B`
  have hAB : ∀ x y, A.Adj x y → B.Adj x y → False := fun x y ha hb =>
    (disjoint_iff_inf_le.mp hDis ⟨ha, hb⟩).elim
  constructor
  · exact fun i => sup_le_sup (hA i) (hB i)
  · intro x y hxy
    by_cases ha : A.Adj x y
    · obtain ⟨i, hi, hu⟩ := hDA x y ha
      exact ⟨i, Or.inl hi, fun j hj => hj.elim (hu j) (fun hc => (hAB x y ha (hB j hc)).elim)⟩
    · have hb : B.Adj x y := hxy.resolve_left ha
      obtain ⟨i, hi, hu⟩ := hCB x y hb
      exact ⟨i, Or.inr hi, fun j hj => hj.elim (fun hd => (ha (hA j hd)).elim) (hu j)⟩

theorem lifted_arc_owners_of (e : W ↪ V) (A : Digraph W) (D : J → Digraph W)
    (h : ∀ x y, A.Adj x y → ∃! i, (D i).Adj x y) :
    ∀ x y, (liftDirectedPair e e A).Adj x y → ∃! i, (liftDirectedPair e e (D i)).Adj x y := by
  rintro _ _ ⟨a, b, rfl, rfl, hab⟩
  simpa only [liftDirectedPair_adj] using h a b hab

variable [Fintype V]

/-- `assemble_original_chord_round`, also recording that the `i`-th system contains
the `i`-th original exceptional path system `C i`. -/
theorem assemble_original_chord_round_keep (Z : Finset V) (H U : Digraph ↥Zᶜ) (E : Digraph V)
    (M D : J → Digraph ↥Zᶜ) (C : J → Digraph V)
    (hDU : ∀ i, D i ≤ U) (hMH : ∀ i, M i ≤ H) (hCE : ∀ i, C i ≤ E)
    (hU : ∀ x y, U.Adj x y → ∃! i, (D i).Adj x y)
    (hH : ∀ x y, H.Adj x y → ∃! i, (M i).Adj x y)
    (hE : ∀ x y, E.Adj x y → ∃! i, (C i).Adj x y)
    (hUH : Disjoint U H)
    (hD : ∀ i, IsDirectedPathSystem (D i)) (hM : ∀ i, IsDirectedPathSystem (M i))
    (hC : ∀ i, IsDirectedPathSystem (C i) ∧ CoversExceptional (C i) Z)
    (hNo : ∀ i x y, (C i).Adj x y → x ∈ Z → y ∉ Z)
    (hApartD : ∀ i x, IncidentTo (D i) x → ¬ IncidentTo (M i ⊔ basicExceptionalPathSystem (C i) Z) x)
    (hApartM : ∀ i x, IncidentTo (M i) x → ¬ IncidentTo (basicExceptionalPathSystem (C i) Z) x) :
    let e : ↥Zᶜ ↪ V := Function.Embedding.subtype (· ∈ Zᶜ)
    let P := liftDirectedPair e e (U ⊔ H) ⊔ E
    Disjoint (liftDirectedPair e e (U ⊔ H)) E →
    ∃ T : J → Digraph V,
      (∀ i, T i ≤ P) ∧ (∀ x y, P.Adj x y → ∃! i, (T i).Adj x y) ∧
      (∀ i, IsDirectedPathSystem (T i) ∧ CoversExceptional (T i) Z) ∧
      (∀ i x y, (T i).Adj x y → x ∈ Z → y ∉ Z) ∧
      (∀ i, basicExceptionalPathSystem (T i) Z = D i ⊔ (M i ⊔ basicExceptionalPathSystem (C i) Z)) ∧
      ∀ i, C i ≤ T i := by
  intro e P hDis
  let L (i : J) := liftDirectedPair e e (D i ⊔ M i)
  let T (i : J) := L i ⊔ C i
  have hUHM := arc_owners_of_disjoint_sup U H D M hUH hDU hMH hU hH
  have hPart := arc_owners_of_disjoint_sup _ E L C hDis
    (fun i => liftDirectedPair_mono e e (hUHM.1 i)) hCE
    (lifted_arc_owners_of e _ _ hUHM.2) hE
  have hSystem (i : J) := chord_original_system_of_ordinary Z (D i ⊔ M i) (C i)
    ((hD i).sup_of_disjoint_vertices (hM i) fun x hx hm => by
      rcases hm with ⟨y,hy⟩ | ⟨y,hy⟩
      · exact hApartD i x hx (Or.inl ⟨y,Or.inl hy⟩)
      · exact hApartD i x hx (Or.inr ⟨y,Or.inl hy⟩))
    (hC i).1 (hC i).2 (hNo i) (fun x hx he => by
      rcases hx with ⟨y,hd | hm⟩ | ⟨y,hd | hm⟩
      · apply hApartD i x (Or.inl ⟨y,hd⟩)
        exact he.imp (fun ⟨a,ha⟩ => ⟨a,Or.inr ha⟩) (fun ⟨a,ha⟩ => ⟨a,Or.inr ha⟩)
      · exact hApartM i x (Or.inl ⟨y,hm⟩) he
      · apply hApartD i x (Or.inr ⟨y,hd⟩)
        exact he.imp (fun ⟨a,ha⟩ => ⟨a,Or.inr ha⟩) (fun ⟨a,ha⟩ => ⟨a,Or.inr ha⟩)
      · exact hApartM i x (Or.inr ⟨y,hm⟩) he)
  refine ⟨T,hPart.1,hPart.2,fun i => ⟨(hSystem i).1,(hSystem i).2.1⟩,
    fun i => (hSystem i).2.2.1,fun i => (hSystem i).2.2.2.trans (sup_assoc ..),
    fun i => le_sup_right⟩

/-- `exists_prepared_chord_systems` with the original exceptional path system `C i`
contained in the `i`-th prepared system. -/
theorem exists_prepared_chord_systems_keep (Z : Finset V) (H U : Digraph ↥Zᶜ) (E : Digraph V)
    (M D : J → Digraph ↥Zᶜ) (C : J → Digraph V) (c : ↥Zᶜ → I) (s : Equiv.Perm I) (K : ℕ)
    (hDU : ∀ i, D i ≤ U) (hMH : ∀ i, M i ≤ H) (hCE : ∀ i, C i ≤ E)
    (hU : ∀ x y, U.Adj x y → ∃! i, (D i).Adj x y)
    (hH : ∀ x y, H.Adj x y → ∃! i, (M i).Adj x y)
    (hE : ∀ x y, E.Adj x y → ∃! i, (C i).Adj x y)
    (hUH : Disjoint U H)
    (hM : ∀ i, IsDirectedPathSystem (M i))
    (hC : ∀ i, IsDirectedPathSystem (C i) ∧ CoversExceptional (C i) Z)
    (hNo : ∀ i x y, (C i).Adj x y → x ∈ Z → y ∉ Z)
    (hApartD : ∀ i x, IncidentTo (D i) x → ¬ IncidentTo (M i ⊔ basicExceptionalPathSystem (C i) Z) x)
    (hApartM : ∀ i x, IncidentTo (M i) x → ¬ IncidentTo (basicExceptionalPathSystem (C i) Z) x)
    (hBasic : ∀ i, let W := D i ⊔ (M i ⊔ basicExceptionalPathSystem (C i) Z)
      IsDirectedPathSystem W ∧
      (∀ j, (freeOut W c j).card = (freeIn W c (s j)).card) ∧
      ∀ j, (finiteSatisfying (fun v => c v = j ∧ IncidentTo W v)).card ≤ K) :
    let e : ↥Zᶜ ↪ V := Function.Embedding.subtype (· ∈ Zᶜ)
    let P := liftDirectedPair e e (U ⊔ H) ⊔ E
    Disjoint (liftDirectedPair e e (U ⊔ H)) E →
    ∃ Q : PreparedChordSystems P Z c s K J, ∀ i, C i ≤ Q.system i := by
  intro e P hDis
  have hD (i : J) : IsDirectedPathSystem (D i) := by
    have h := (hBasic i).1
    exact ⟨fun x hx => h.acyclic x (Relation.TransGen.mono (fun _ _ he => Or.inl he) x x hx),
      fun a b => h.out_unique (Or.inl a) (Or.inl b),
      fun a b => h.in_unique (Or.inl a) (Or.inl b)⟩
  obtain ⟨Q,hLe,hOwn,hPath,hNo',hEq,hKeep⟩ := assemble_original_chord_round_keep Z H U E M D C
    hDU hMH hCE hU hH hE hUH hD hM hC hNo hApartD hApartM hDis
  refine ⟨⟨Q,hLe,hOwn,fun i => (hPath i).1,fun i => (hPath i).2,hNo',?_,?_⟩,hKeep⟩
  · intro i
    rw [hEq]
    exact (hBasic i).2.1
  · intro i j
    rw [hEq]
    exact (hBasic i).2.2 j

/-- `prepare_original_chord_round`, also recording that the `i`-th prepared system
contains the `i`-th original exceptional path system `C i`. -/
theorem prepare_original_chord_round_keep [Fintype I] {n b g count cap scale ell k m : ℕ} [NeZero g]
    (Z : Finset V) (rank : ↥Zᶜ → Fin (n+2)) (quarter : ↥Zᶜ → Fin 4)
    (parent : Fin (n+2) → I) (s : Equiv.Perm I) (root : I)
    (σ : Equiv.Perm ↥Zᶜ) (H : Digraph ↥Zᶜ) (kind : ↥Zᶜ → Fin g)
    (P : OrderedResidueMatchings H kind (b*10) count cap 10)
    (E : Digraph V) (C : Fin (b*10) → Digraph V) (owner : Fin (n+2) → I)
    (Q : Fin (n+2) × Fin 4 → Finset ↥Zᶜ)
    (M : ∀ j : Fin (n+2) × Fin 4, Fin k → Q j ≃ Q (finRotate (n+2) j.1,j.2))
    (hCycle : ∀ i, s.SameCycle root i) (hσ : ∀ x y, H.Adj x y ↔ σ x = y)
    (hPos : 0 < k*m) (hQ : 110 < 10*b) (hScale : 24 ≤ scale)
    (hRoom : 3*(130*scale) ≤ m) (hSize : ∀ j, (Q j).card = m)
    (hCell : ∀ j v, v ∈ Q j → rank v = j.1 ∧ quarter v = j.2)
    (hBank : ∀ j p q, p ≠ q → ∀ x, M j p x ≠ M j q x)
    (hLo : (b*10)*(12*scale) ≤ 4*(k*m)) (hHi : 4*(k*m) ≤ (b*10)*(12*(scale+1)))
    (hFibre : ∀ x, (finiteSatisfying (fun j => parent j = x)).card = ell)
    (hCluster : ∀ x, (finiteSatisfying (fun v => parent (rank v) = x)).card =
      (finiteSatisfying (fun v => parent (rank v) = s x)).card)
    (hBlock : ∀ j x,
      (∑ e, if owner e = j ∧ parent e = x then (1:ℕ) else 0) + (if j = x then 1 else 0) =
      (∑ e, if owner e = j ∧ parent (finRotate (n+2) e) = s x then (1:ℕ) else 0) +
        (if j = s x then 1 else 0))
    (hCap : 3*cap ≤ scale)
    (hCE : ∀ i, C i ≤ E) (hEO : ∀ x y, E.Adj x y → ∃! i, (C i).Adj x y)
    (hC : ∀ i, IsDirectedPathSystem (C i) ∧ CoversExceptional (C i) Z)
    (hNo : ∀ i x y, (C i).Adj x y → x ∈ Z → y ∉ Z) :
    let basic (i : Fin (b*10)) := basicExceptionalPathSystem (C i) Z
    let c := parent ∘ rank
    let e : ↥Zᶜ ↪ V := Function.Embedding.subtype (· ∈ Zᶜ)
    let U := successorCellMatchingUnion Q ((finRotate (n+2)).prodCongr (Equiv.refl (Fin 4))) M
    Disjoint U H → Disjoint (liftDirectedPair e e (U ⊔ H)) E →
    (∀ i, Disjoint (finiteSatisfying (IncidentTo (P.matching i))) (finiteSatisfying (IncidentTo (basic i)))) →
    (∀ i j, residueCyclicClose 10 i j →
      Disjoint (finiteSatisfying (IncidentTo (P.matching i ⊔ basic i)))
        (finiteSatisfying (IncidentTo (P.matching j ⊔ basic j)))) →
    (∀ i x, (finiteSatisfying (fun v => c v = x ∧ IncidentTo (basic i) v)).card ≤ cap) →
    (∀ i x, (∑ a : Arc (basic i), if c a.val.1 = x then (1:ℕ) else 0) =
      ∑ a : Arc (basic i), if c a.val.2 = s x then (1:ℕ) else 0) →
    ∃ T : PreparedChordSystems (liftDirectedPair e e (U ⊔ H) ⊔ E) Z c s
      (scale+2*(ell*(13*scale))) (Fin (b*10)), ∀ i, C i ≤ T.system i := by
  intro basic c e U hUH hDis hCApart hSep hTouch hBalance
  let slot : Fin b × Fin 10 ≃ Fin (b*10) := finProdFinEquiv
  obtain ⟨D,hPart,hLe,hAway,hReady⟩ := prepare_basic_chord_round rank quarter parent s root σ H
    kind P basic owner Q M hCycle hσ hPos hQ hScale hRoom hSize hCell hBank hLo hHi hFibre
    hCluster hBlock hCap (fun i => basicExceptionalPathSystem.isDirectedPathSystem (hC i).1)
    hCApart hSep hTouch hBalance
  let walk (i : Fin (b*10)) := D (slot.symm i)
  have hWalkOwn (x y : ↥Zᶜ) (he : U.Adj x y) : ∃! i, (walk i).Adj x y := by
    obtain ⟨j,hj,hUnique⟩ := (hPart x y).mp he
    refine ⟨slot j,by simpa only [walk,slot.symm_apply_apply] using hj,?_⟩
    intro i hi
    have he' := hUnique (slot.symm i) hi
    exact (slot.apply_symm_apply i).symm.trans (congrArg slot he')
  exact exists_prepared_chord_systems_keep Z H U E P.matching walk C c s _ (fun i => hLe (slot.symm i))
    P.matching_le hCE hWalkOwn (fun x y h => (P.partition x y).mp h) hEO hUH P.pathSystem
    hC hNo (fun i x h => by simpa only [slot,Equiv.apply_symm_apply,basic] using hAway (slot.symm i) x h)
    (fun i v hv hc => disjoint_left.mp (hCApart i) (mem_finiteSatisfying.mpr hv) (mem_finiteSatisfying.mpr hc))
    (fun i => by simpa only [slot,Equiv.apply_symm_apply,basic] using hReady (slot.symm i)) hDis

set_option maxHeartbeats 600000 in
/-- `prepare_chord_systems_from_interval_cells`, also recording which exceptional path
system each prepared system contains: there is a bijection `π` between the prepared systems
and the exceptional path systems `C a i` with `C (π j) ≤ Q.system j`. -/
theorem prepare_chord_systems_from_interval_cells_keep {S : Type*} [Fintype I] [Fintype S]
    {r n b d g f t u scale ell k m : ℕ} [NeZero g] [NeZero (b*10)]
    (Z : Finset V) (rank : ↥Zᶜ → Fin (n+2)) (quarter : ↥Zᶜ → Fin 4)
    (parent : Fin (n+2) → I) (s : Equiv.Perm I) (root : I)
    (H : Digraph ↥Zᶜ) (coarse : ↥Zᶜ → Fin g)
    (A : Fin f → Finset ↥Zᶜ) (owner : Fin f → Fin g) (next : Equiv.Perm (Fin f))
    (cells : Fin f × S → Finset ↥Zᶜ) (slot : Fin (b*10) ≃ Fin f × (S × Fin t))
    (C : Fin r → Fin f × (S × Fin t) → Digraph V)
    (walkOwner : Fin (n+2) → I) (Q : Fin (n+2) × Fin 4 → Finset ↥Zᶜ)
    (M : ∀ j : Fin (n+2) × Fin 4, Fin (r*k) → Q j ≃ Q (finRotate (n+2) j.1,j.2))
    (hReg : ∀ v, inDegree H v = r ∧ outDegree H v = r)
    (hLoop : ∀ v, ¬ H.Adj v v) (hd : 0 < d) (hSize : 3*d ≤ Fintype.card ↥Zᶜ)
    (hLarge : 802 ≤ g) (hCount : b*10 = d*3*g.choose 2) (hSlots : 200 ≤ b*10)
    (hCoarse : 200*g ≤ g.choose 2) (hFine : 400*u ≤ f) (ht : 300*t ≤ b*10)
    (hOwner : ∀ j v, v ∈ A j → coarse v = owner j)
    (hOwnerSize : ∀ a, (finiteSatisfying (fun j => owner j = a)).card ≤ u)
    (hCellSub : ∀ j, cells j ⊆ A j.1)
    (hApart : ∀ i j, i ≠ j → Disjoint (cells i) (cells j))
    (hCycle : ∀ i, s.SameCycle root i)
    (hPos : 0 < k*m) (hScale : 24 ≤ scale) (hRoom : 3*(130*scale) ≤ m)
    (hWalkSize : ∀ j, (Q j).card = m)
    (hWalkCell : ∀ j v, v ∈ Q j → rank v = j.1 ∧ quarter v = j.2)
    (hBank : ∀ j p q, p ≠ q → ∀ x, M j p x ≠ M j q x)
    (hLo : (b*10)*(12*scale) ≤ 4*(k*m)) (hHi : 4*(k*m) ≤ (b*10)*(12*(scale+1)))
    (hFibre : ∀ x, (finiteSatisfying (fun j => parent j = x)).card = ell)
    (hCluster : ∀ x, (finiteSatisfying (fun v => parent (rank v) = x)).card =
      (finiteSatisfying (fun v => parent (rank v) = s x)).card)
    (hBlock : ∀ j x,
      (∑ e, if walkOwner e = j ∧ parent e = x then (1:ℕ) else 0) + (if j = x then 1 else 0) =
      (∑ e, if walkOwner e = j ∧ parent (finRotate (n+2) e) = s x then (1:ℕ) else 0) +
        (if j = s x then 1 else 0))
    (hCap : 3*(2*g^2*Fintype.card ↥Zᶜ/(b*10)) ≤ scale)
    (hDisC : ∀ i j : Fin r × (Fin f × (S × Fin t)), i ≠ j →
      Disjoint (C i.1 i.2) (C j.1 j.2))
    (hC : ∀ a i, IsDirectedPathSystem (C a i) ∧ CoversExceptional (C a i) Z)
    (hNo : ∀ a i x y, (C a i).Adj x y → x ∈ Z → y ∉ Z) :
    letI : DecidableEq ↥Zᶜ := Classical.decEq _
    let basic a i := basicExceptionalPathSystem (C a i) Z
    let support a i := finiteSatisfying (IncidentTo (basic a i))
    let c := parent ∘ rank
    let e : ↥Zᶜ ↪ V := Function.Embedding.subtype (· ∈ Zᶜ)
    let rotate := (finRotate (n+2)).prodCongr (Equiv.refl (Fin 4))
    let U := successorCellMatchingUnion Q rotate M
    let E := ⨆ i : Fin r × (Fin f × (S × Fin t)), C i.1 i.2
    Disjoint H U → Disjoint (liftDirectedPair e e H ⊔ liftDirectedPair e e U) E →
    (∀ a i, support a i ⊆ cells (i.1,i.2.1) ∪ cells (next i.1,i.2.1)) →
    (∀ a i x, (finiteSatisfying (fun v => c v = x ∧ IncidentTo (basic a i) v)).card
      ≤ 2*g^2*Fintype.card ↥Zᶜ/(b*10)) →
    (∀ a i x, (∑ p : Arc (basic a i), if c p.val.1 = x then (1:ℕ) else 0) =
      ∑ p : Arc (basic a i), if c p.val.2 = s x then (1:ℕ) else 0) →
    ∃ (R : PreparedChordSystems (liftDirectedPair e e H ⊔ liftDirectedPair e e U ⊔ E)
      Z c s (scale+2*(ell*(13*scale))) (Fin (r*(b*10))))
      (π : Fin (r*(b*10)) ≃ Fin r × (Fin f × (S × Fin t))),
      ∀ j, C (π j).1 (π j).2 ≤ R.system j := by
  classical
  intro basic support c e rotate U E hHU hDis hSupport hTouch hBalance
  have hFactors := partition_regular_residue_with_permutations H r d hReg hLoop coarse
    hd hSize hLarge
  dsimp only at hFactors
  rw [←hCount] at hFactors
  obtain ⟨σ,F,P,hσ,hF,hFO,_⟩ := hFactors
  let banks (a : Fin r) (j : Fin (n+2) × Fin 4) (p : Fin k) :=
    M j (finProdFinEquiv (a,p))
  let U' (a : Fin r) := successorCellMatchingUnion Q rotate (banks a)
  let E' (a : Fin r) := ⨆ i, C a i
  have hQApart (i j : Fin (n+2) × Fin 4) (hne : i ≠ j) : Disjoint (Q i) (Q j) := by
    rw [disjoint_left]
    intro v hi hj
    obtain ⟨hi₁,hi₂⟩ := hWalkCell i v hi
    obtain ⟨hj₁,hj₂⟩ := hWalkCell j v hj
    exact hne (Prod.ext (hi₁.symm.trans hj₁) (hi₂.symm.trans hj₂))
  have hBanks := partition_successor_matching_bank Q rotate M hQApart hBank
  obtain ⟨hUO,hU,_⟩ := hBanks
  have hE (a : Fin r) : E' a ≤ E :=
    iSup_le (fun i => le_iSup (fun q : Fin r × (Fin f × (S × Fin t)) => C q.1 q.2) (a,i))
  have hEO (x y : V) (hxy : E.Adj x y) : ∃! a, (E' a).Adj x y := by
    obtain ⟨⟨a,i⟩,hi⟩ := Digraph.iSup_adj.mp hxy
    refine ⟨a,Digraph.iSup_adj.mpr ⟨i,hi⟩,?_⟩
    intro a' ha'
    obtain ⟨i',hi'⟩ := Digraph.iSup_adj.mp ha'
    by_contra hne
    exact disjoint_iff_inf_le.mp (hDisC (a',i') (a,i) (fun he => hne (congrArg Prod.fst he)))
      ⟨hi',hi⟩
  let W (a : Fin r) := liftDirectedPair e e (U' a ⊔ F a) ⊔ E' a
  have hRounds (a : Fin r) : ∃ (assign : Fin (b*10) ≃ Fin f × (S × Fin t))
      (T : PreparedChordSystems (W a) Z c s (scale+2*(ell*(13*scale))) (Fin (b*10))),
      ∀ i, C a (assign i) ≤ T.system i := by
    obtain ⟨assign,hLocal,hSeparated⟩ := assign_exceptional_systems_to_ordered_residue
      (P a) next A owner cells (support a) slot u hSlots hCount hCoarse hFine ht
      hOwner hOwnerSize hCellSub hApart (hSupport a)
    let D (i : Fin (b*10)) := C a (assign i)
    have hDO (x y : V) (hxy : (E' a).Adj x y) : ∃! i, (D i).Adj x y := by
      obtain ⟨j,hj⟩ := Digraph.iSup_adj.mp hxy
      refine ⟨assign.symm j,by simpa only [D,Equiv.apply_symm_apply] using hj,?_⟩
      intro i hi
      apply assign.injective
      rw [Equiv.apply_symm_apply]
      by_contra hn
      exact disjoint_iff_inf_le.mp
        (hDisC (a,assign i) (a,j) (fun he => hn (congrArg Prod.snd he))) ⟨hi,hj⟩
    have hRoundDis : Disjoint (liftDirectedPair e e (U' a ⊔ F a)) (E' a) := by
      apply hDis.mono ?_ (hE a)
      rw [lift_directed_pair_sup, sup_comm]
      exact sup_le_sup (liftDirectedPair_mono e e (hF a)) (liftDirectedPair_mono e e (hU a))
    have hSep : ∀ i j, residueCyclicClose 10 i j →
        Disjoint (finiteSatisfying (IncidentTo ((P a).matching i ⊔ basicExceptionalPathSystem (D i) Z)))
          (finiteSatisfying (IncidentTo ((P a).matching j ⊔ basicExceptionalPathSystem (D j) Z))) := by
      intro i j hij
      letI : DecidableEq ↥Zᶜ := Classical.decEq _
      have hFootprint (G₁ G₂ : Digraph ↥Zᶜ) :
          finiteSatisfying (IncidentTo (G₁ ⊔ G₂)) =
            finiteSatisfying (IncidentTo G₁) ∪ finiteSatisfying (IncidentTo G₂) := by
        simpa only [true_and] using chord_footprint_sup G₁ G₂ (fun _ => True)
      simpa only [hFootprint] using hSeparated i j hij
    obtain ⟨T,hT⟩ := prepare_original_chord_round_keep Z rank quarter parent s root (σ a) (F a) coarse
      (P a) (E' a) D walkOwner Q (banks a) hCycle (hσ a) hPos (by omega) hScale hRoom
      hWalkSize hWalkCell
      (fun j p q hp x => hBank j _ _ (fun he => hp (congrArg Prod.snd (finProdFinEquiv.injective he))) x)
      hLo hHi hFibre hCluster hBlock hCap
      (fun i => le_iSup (C a) (assign i)) hDO (fun i => hC a (assign i))
      (fun i => hNo a (assign i))
      (hHU.symm.mono (hU a) (hF a)) hRoundDis hLocal
      hSep (fun i => hTouch a (assign i)) (fun i => hBalance a (assign i))
    exact ⟨assign,T,hT⟩
  choose assign T hT using hRounds
  obtain ⟨hW,hWO⟩ := combine_chord_round_arc_owners Z H U E F U' E' hHU
    hF hU hE (fun x y => (hFO x y).mp) (fun x y => (hUO x y).mp) hEO hDis
  refine ⟨(combine_prepared_chord_rounds _ W Z c s _ T hW hWO).reindex finProdFinEquiv.symm,
    finProdFinEquiv.symm.trans (Equiv.prodCongrRight assign),?_⟩
  intro j
  exact hT _ _

set_option maxHeartbeats 900000 in
/-- `prepare_chord_systems_from_wound_factors`, also recording which exceptional
interval piece each prepared system contains: an injective `π` from the prepared systems to the
pieces `F a j` with `(F (π i).1 (π i).2).digraph ≤ R.system i` (the numbers of systems and of
pieces agree, so `π` is a bijection). -/
theorem prepare_chord_systems_from_wound_factors_keep {V : Type*} [Fintype V]
    {G : Digraph V} {r g u n p t ell w a m b d : ℕ}
    (Z : Finset V) (hg : 802 ≤ g) (hu : 0 < u) (ha : 0 < a) (hell : 0 < ell)
    (hm : m = 4*ell*a) (hLarge : 24*(g*u) ≤ 8*g^2*m) (hFine : 4*ell*390*(8*g^2) ≤ g*u)
    (hBC : b*10 = (g*u)*((g*u)*(n+1))) (hCount : b*10 = d*3*g.choose 2)
    (hd : 0 < d) (hSize : 3*d ≤ Fintype.card ↥Zᶜ) (hPC : p*t = (g*u)*(n+1))
    (hSlotsMin : 300 ≤ (g*u)*p) (hWalkSize : 2 ≤ w) :
    let f := g*u
    let k := f*(n+1)
    let s := finRotate k
    let bank := 96*ell*g^2*k
    let scale := (8*g^2*m)/f
    let K := scale+2*(ell*(13*scale))
    ∀ (c : ↥Zᶜ → Fin k) (order : Fin w ≃ Fin ell × Fin k)
      (l : Fin k → List (Fin k)) (W : Fin ell → Equiv.Perm (Fin k))
      (Q : Fin w × Fin 4 → Finset ↥Zᶜ)
      (M : ∀ j : Fin w × Fin 4, Fin (r*bank) → Q j ≃ Q (finRotate w j.1,j.2))
      (C : Fin p × Fin k → Finset V) (mStyle : ℕ) (_hTouch : mStyle*(g*u) ≤ 2*g^2*m),
    let parent (j : Fin w) := (order j).2
    let next := (Equiv.refl (Fin p)).prodCongr (finRotate f)
    let A (j : Fin p × Fin f) := univ.biUnion (fun i : Fin (n+1) => C (j.1,intervalPosition j.2 i))
    let S (j : Fin p × Fin f) := C (j.1,intervalPosition j.2 (0 : Fin (n+1)))
    ∀ (F : Fin (r*t) → ∀ j, OriginalInterval G Z (A j ∪ S (next j)) (S j) (S (next j))),
    (∀ j, (Q j).card = a) → (∀ j v, v ∈ Q j → c v = parent j.1) →
    (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) →
    (∀ j i i', i ≠ i' → ∀ x, M j i x ≠ M j i' x) →
    (∀ v, ∃ j, v ∈ Q j) →
    (∀ j, parent (finRotate w j) = W (order j).1 (parent j)) →
    (∀ j, (j :: l j).getLast? = some (s j)) →
    (∀ x y, ((univ : Finset (Fin ell)).filter (fun j => W j x = y)).card =
      elementaryChordMultiplicity s l x y + if s x = y then
        ell - (∑ z, elementaryChordMultiplicity s l x z) else 0) →
    (∀ j, (C j).card = mStyle) → (∀ j, Disjoint (C j) Z) → (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
    (∀ x ∉ Z, ∃ j, x ∈ C j) → (∀ j (v : ↥Zᶜ), v.val ∈ C j → c v = j.2) →
    Pairwise (fun i j => Disjoint (⨆ v, (F i v).digraph) (⨆ v, (F j v).digraph)) →
    let E : Digraph V := ⨆ i, ⨆ j, (F i j).digraph
    let U : Digraph ↥Zᶜ := successorCellMatchingUnion Q ((finRotate w).prodCongr (Equiv.refl (Fin 4))) M
    let e : ↥Zᶜ ↪ V := Function.Embedding.subtype (· ∈ Zᶜ)
    ∀ H : Digraph V,
      (∀ x y, H.Adj x y → x ∉ Z ∧ y ∉ Z) →
      (∀ x, inDegree (induced H Zᶜ) x = r ∧ outDegree (induced H Zᶜ) x = r) →
      (∀ x, ¬ H.Adj x x) →
      Disjoint H (liftDirectedPair e e U) → Disjoint (H ⊔ liftDirectedPair e e U) E →
      ∃ (R : PreparedChordSystems (H ⊔ liftDirectedPair e e U ⊔ E)
        Z c s K (Fin r × Fin (f*k))) (π : Fin r × Fin (f*k) → Fin (r*t) × (Fin p × Fin f)),
        Function.Injective π ∧ ∀ i, (F (π i).1 (π i).2).digraph ≤ R.system i := by
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hWalkSize
  have hw : w = z+2 := by omega
  clear hz
  subst w
  intro f k s bank scale K cluster order l W Q M C mStyle hTouch parent next A S F
    hQ hParent hQDis hM hCoverQ hStep hEnd hMult hC hCZ hDisC hCoverC hLabel hF E U e H hSupp hHReg hHLoop hHU hE
  let loc (v : ↥Zᶜ) := (hCoverQ v).choose
  let rank (v : ↥Zᶜ) := (loc v).1
  let quarter (v : ↥Zᶜ) := (loc v).2
  have hRank (j : Fin (z+2) × Fin 4) (v : ↥Zᶜ) (hv : v ∈ Q j) : rank v = j.1 ∧ quarter v = j.2 := by
    have hLoc : loc v = j := by
      by_contra hne
      exact disjoint_left.mp (hQDis _ _ hne) (hCoverQ v).choose_spec hv
    exact ⟨congrArg Prod.fst hLoc,congrArg Prod.snd hLoc⟩
  have hCoord : cluster = parent ∘ rank := funext (fun v => hParent (loc v) v (hCoverQ v).choose_spec)
  subst cluster
  let c := parent ∘ rank
  have hFPos : 0 < f := Nat.mul_pos (by omega) hu
  have hF₂ : 2 ≤ f := (show 2 ≤ g by omega).trans (Nat.le_mul_of_pos_right _ hu)
  have hKPos : 0 < k := Nat.mul_pos hFPos (by omega)
  have hK₂ : 2 ≤ k := hF₂.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hMPos : 0 < m := by rw [hm]; positivity
  have : NeZero g := ⟨by omega⟩
  change b*10 = f*k at hBC
  change p*t = k at hPC
  have hBPos : 0 < b*10 := hBC.symm ▸ Nat.mul_pos hFPos hKPos
  have : NeZero (b*10) := ⟨hBPos.ne'⟩
  let root : Fin k := ⟨0,hKPos⟩
  have hCycle (x : Fin k) : s.SameCycle root x :=
    (isCycle_finRotate_of_le hK₂).sameCycle (finRotate_interval_ne_self hK₂ _) (finRotate_interval_ne_self hK₂ _)
  obtain ⟨hFibre,walkOwner,hBlock⟩ := indexed_walk_chord_blocks s l root W order hStep hEnd (fun x y => by
    convert hMult x y using 1
    · congr 1
      exact filter_congr_decidable _ _ _
    · by_cases h : s x = y <;> simp [h])
  have hCluster (x : Fin k) : (finiteSatisfying (fun v => c v = x)).card = m :=
    (physical_walk_quarter_cluster_card rank quarter parent Q ell a hFibre hCoverQ hRank hQ x).trans hm.symm
  obtain ⟨hScale,hLo,hHi,_,hRoom,hCapB,_⟩ :=
    chord_round_integer_scales f g ell k m a hFPos hKPos hm hLarge hFine
  let split : Fin k ≃ Fin f × Fin (n+1) := finProdFinEquiv.symm
  let owner (j : Fin f) : Fin g := (finProdFinEquiv.symm j : Fin g × Fin u).1
  let coarse (v : ↥Zᶜ) := owner (split (c v)).1
  let area (j : Fin f) := finiteSatisfying (fun v => (split (c v)).1 = j)
  let cells (j : Fin f × Fin p) := (A (j.2,j.1)).subtype (· ∈ Zᶜ)
  let D (i : Fin r) (j : Fin f × (Fin p × Fin t)) := (F (finProdFinEquiv (i,j.2.2)) (j.2.1,j.1)).digraph
  have hArea (j : Fin f) (v : ↥Zᶜ) (hv : v ∈ area j) : coarse v = owner j :=
    congrArg owner ((mem_finiteSatisfying (p := fun z => (split (c z)).1 = j)).mp hv)
  have hOwnerSize (z : Fin g) : (finiteSatisfying (fun j => owner j = z)).card ≤ u :=
    ((canonical_chord_interval_labels g u (n+1)).2.2 z).le
  have hSub (j : Fin f × Fin p) : cells j ⊆ area j.1 := by
    intro v hv
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp (mem_subtype.mp hv)
    exact mem_finiteSatisfying.mpr ((congrArg (fun k => (split k).1) (hLabel _ v hz)).trans
      (congrArg Prod.fst (split.apply_symm_apply (j.1,z))))
  have hSlotCard : Fintype.card (Fin f × (Fin p × Fin t)) = b*10 := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,hPC,hBC]
  let slot : Fin (b*10) ≃ Fin f × (Fin p × Fin t) := (Fintype.equivFinOfCardEq hSlotCard).symm
  have hCoarse : 200*g ≤ g.choose 2 := by have h := residue_spacing_ten_bound hg; omega
  have hSlots : 200 ≤ b*10 := by
    rw [hCount]
    have h := Nat.le_mul_of_pos_left (g.choose 2) (show 0 < d*3 by positivity)
    omega
  have ht : 300*t ≤ b*10 := by
    rw [hBC,←hPC,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right t hSlotsMin
  have hOrdSize : Fintype.card ↥Zᶜ = k*m := by
    classical
    let B (i : Fin k) := finiteSatisfying (fun v => c v = i)
    have hUnion : univ.biUnion B = univ := by
      ext v
      simp only [mem_biUnion,mem_univ,true_and,B,mem_finiteSatisfying,iff_true]
      exact ⟨c v,rfl⟩
    have hDis : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint B := by
      intro i _ j _ hij
      exact disjoint_left.mpr (fun v hv hv' => hij (
        ((mem_finiteSatisfying (p := fun z => c z = i)).mp hv).symm.trans
        ((mem_finiteSatisfying (p := fun z => c z = j)).mp hv')))
    rw [←card_univ,←hUnion,card_biUnion hDis]
    simp only [B,hCluster,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  have hCap : 3*(2*g^2*Fintype.card ↥Zᶜ/(b*10)) ≤ scale := by rwa [hOrdSize,hBC]
  have hTouch' : mStyle ≤ 2*g^2*Fintype.card ↥Zᶜ/(b*10) := by
    apply (Nat.le_div_iff_mul_le hBPos).mpr
    rw [hBC,hOrdSize]
    calc
      mStyle*(f*k) = (mStyle*f)*k := (Nat.mul_assoc mStyle f k).symm
      _ ≤ (2*g^2*m)*k := Nat.mul_le_mul_right k hTouch
      _ = 2*g^2*(k*m) := by ring
  obtain ⟨hUnion,hDDis,hApart,hData⟩ := wound_chord_factor_round_data Z C c hF₂ hC hCZ hDisC hCoverC hLabel F hF
  change (⨆ i : Fin r × (Fin f × (Fin p × Fin t)), D i.1 i.2) = E at hUnion
  have hLift : liftDirectedPair e e (induced H Zᶜ) = H := by
    ext x y
    constructor
    · rintro ⟨a,b,rfl,rfl,h⟩
      exact h
    · intro h
      obtain ⟨hx,hy⟩ := hSupp x y h
      exact ⟨⟨x,mem_compl.mpr hx⟩,⟨y,mem_compl.mpr hy⟩,rfl,rfl,h⟩
  have hApartHU : Disjoint (induced H Zᶜ) U := by
    apply disjoint_iff_inf_le.mpr
    rintro x y ⟨hx,hy⟩
    exact disjoint_iff_inf_le.mp hHU ⟨hx,(liftDirectedPair_adj e e U x y).mpr hy⟩
  rw [←hUnion,←hLift] at hE ⊢
  obtain ⟨R0,π0,hπ0⟩ := prepare_chord_systems_from_interval_cells_keep Z rank quarter parent s root (induced H Zᶜ)
    coarse area owner (finRotate f) cells slot D walkOwner Q M hHReg (fun x => hHLoop x.val)
    hd hSize hg hCount hSlots hCoarse
    (Nat.mul_le_mul_right u (by omega)) ht hArea hOwnerSize hSub hApart hCycle (Nat.mul_pos (by positivity) ha)
    hScale hRoom hQ hRank hM (by rw [hBC]; exact hLo) (by rw [hBC]; exact hHi) hFibre
    (fun x => (hCluster x).trans (hCluster (s x)).symm) hBlock hCap
    (fun _ _ h => hDDis h) (fun i j => ⟨(hData i j).1,(hData i j).2.1⟩)
    (fun i j => (hData i j).2.2.1) hApartHU hE
    (fun i j v hv => by simpa only [mem_union] using (hData i j).2.2.2.1 hv)
    (fun i j x => ((hData i j).2.2.2.2.1 x).trans hTouch') (fun i j x => by
      convert (hData i j).2.2.2.2.2 x using 1 <;> apply sum_congr rfl <;> intro z _ <;> split_ifs <;> rfl)
  let ρ : Fin r × Fin (f*k) ≃ Fin (r*(b*10)) :=
    finProdFinEquiv.trans (finCongr (congrArg (r*·) hBC.symm))
  let τ (q : Fin r × (Fin f × (Fin p × Fin t))) : Fin (r*t) × (Fin p × Fin f) :=
    (finProdFinEquiv (q.1,q.2.2.2),(q.2.2.1,q.2.1))
  have hτ : Function.Injective τ := by
    rintro ⟨a,j₁,j₂,j₃⟩ ⟨a',j₁',j₂',j₃'⟩ h
    simp only [τ,Prod.mk.injEq] at h
    obtain ⟨h₁,h₂,h₃⟩ := h
    have h₄ := finProdFinEquiv.injective h₁
    simp only [Prod.mk.injEq] at h₄
    obtain ⟨rfl,rfl⟩ := h₄
    subst h₂ h₃
    rfl
  exact ⟨R0.reindex ρ,τ ∘ π0 ∘ ρ,hτ.comp (π0.injective.comp ρ.injective),fun i => hπ0 (ρ i)⟩

end OverfullWork.DirectedRobustExpansion
