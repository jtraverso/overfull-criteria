module

public import OverfullWork.ChenShanPaletteSpecialFactors

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {h f ℓ s n : ℕ} {core A B : Finset V} {D G : Digraph V}
variable {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}

/-- Every augmentation occurrence connects the named shores in its
prescribed phase. The request index retains its color and interval. -/
theorem PaletteSpecialFactorWitness.augmentation_endpoints (P : PaletteSpecialFactorWitness I) :
    ∀ e, P.realization.gL e ∈ A ∧ P.realization.gR e ∈ B := by
  intro e
  obtain ⟨i,hi,hL⟩ := P.realization.aug_left_position e
  obtain ⟨j,hj,hR⟩ := P.realization.aug_right_position e
  refine ⟨?_,I.odd_side e.1.1 j (by omega) hR⟩
  by_cases hPhase : e.1.2.2 = 0
  · apply I.even_side e.1.1 i (by omega)
    change _ ∈ I.interval _ _
    simpa only [ite_eq_left hPhase,Nat.add_zero] using hL
  · apply I.even_side e.1.1 (i+1) (by omega)
    change _ ∈ I.interval _ _
    simpa only [ite_eq_right hPhase,Nat.mul_add,Nat.mul_one] using hL

/-- Within one color the added occurrences form a matching. None of
their endpoints belongs to the original covered set of that color. -/
theorem PaletteSpecialFactorWitness.augmentation_unique_incidence (P : PaletteSpecialFactorWitness I) :
    ∀ e e', e.1 = e'.1 → ∀ v,
      (P.realization.gL e = v ∨ P.realization.gR e = v) →
      (P.realization.gL e' = v ∨ P.realization.gR e' = v) →
      e = e' := by
  intro e e' he v hp hq
  have hMatch := P.realization.aug_matching e.1
  have h₁ := P.augmentation_endpoints e
  have h₂ := P.augmentation_endpoints e'
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact hMatch.1 (by rfl) (by exact he.symm) (hp.trans hq.symm)
  · exact (disjoint_left.mp I.side_disjoint (hp ▸ h₁.1) (hq ▸ h₂.2)).elim
  · exact (disjoint_left.mp I.side_disjoint (hq ▸ h₂.1) (hp ▸ h₁.2)).elim
  · exact hMatch.2 (by rfl) (by exact he.symm) (hp.trans hq.symm)

/-- In a special interval, auxiliary arcs and the original augmented
color cover exactly the same core vertices. The characterization
uses the actual occupied sets of the realized paths. -/
theorem PaletteSpecialFactorWitness.occupied_phase_iff (P : PaletteSpecialFactorWitness I)
    (c : Fin h × Fin f) (j : Fin s) (u : Fin 2) (v : V) :
    (v ∈ I.blocked (c,j,u) ∨
      ∃ e, e.1 = (c,j,u) ∧ (P.realization.gL e = v ∨ P.realization.gR e = v)) ↔
      ∃ i : ℕ, i < 2*ℓ ∧ (if i % 2 = 0 then (0:Fin 2) else 1) = u ∧
        (v ∈ P.realization.U c j i ∨ v ∈ P.realization.W c j i) := by
  constructor
  · rintro (hv | ⟨e,he,hv⟩)
    · have hBlock := (paletteCoveredCore_properties (I.colour c) A B (I.interior c)
        (finProdFinEquiv (j,u)) I.side_disjoint (I.bounds c) (fun w hw h => I.outside c w hw h _)).1
      obtain ⟨k,hk,hTop,hAt⟩ := I.interior_covered c v (mem_inter.mp (hBlock hv)).2
      by_cases hu : u = 0
      · subst u
        by_cases hp : k % 2 = 0
        · refine ⟨k,hTop,by simp [hp],Or.inl ?_⟩
          rw [P.realization.source_occupied,ite_eq_left hp]
          exact mem_inter.mpr ⟨hAt,mem_union_left _ hv⟩
        · have hPrev : (k-1)%2 = 0 := by omega
          refine ⟨k-1,by omega,by simp [hPrev],Or.inr ?_⟩
          rw [P.realization.target_occupied,ite_eq_left hPrev,show k-1+1 = k by omega]
          exact mem_inter.mpr ⟨hAt,mem_union_left _ hv⟩
      · have hu' : u = 1 := by fin_cases u <;> simp_all
        subst u
        by_cases hp : k % 2 = 0
        · have hPrev : (k-1)%2 ≠ 0 := by omega
          refine ⟨k-1,by omega,by simp [hPrev],Or.inr ?_⟩
          rw [P.realization.target_occupied,ite_eq_right hPrev,show k-1+1 = k by omega]
          exact mem_inter.mpr ⟨hAt,mem_union_left _ hv⟩
        · refine ⟨k,hTop,by simp [hp],Or.inl ?_⟩
          rw [P.realization.source_occupied,ite_eq_right hp]
          exact mem_inter.mpr ⟨hAt,mem_union_left _ hv⟩
    · have hReq := (P.realization.requests_exact c j u e).mpr he
      rcases hv with rfl | rfl
      · obtain ⟨i,hi,hL⟩ := P.realization.aug_left_position e
        change e.1 = _ at he
        simp only [he] at hL
        by_cases hu : u = 0
        · subst u
          have hp : (2*i)%2=0 := by omega
          refine ⟨2*i,by omega,by simp [hp],Or.inl ?_⟩
          rw [P.realization.source_occupied,ite_eq_left hp]
          exact mem_inter.mpr ⟨by simpa using hL,mem_union_right _ (mem_image_of_mem _ hReq)⟩
        · have hu' : u = 1 := by fin_cases u <;> simp_all
          subst u
          have hp : (2*i+1)%2 ≠ 0 := by omega
          refine ⟨2*i+1,by omega,by simp,Or.inr ?_⟩
          rw [P.realization.target_occupied,ite_eq_right hp]
          exact mem_inter.mpr ⟨by simpa [Nat.add_assoc] using hL,
            mem_union_right _ (mem_image_of_mem _ hReq)⟩
      · obtain ⟨i,hi,hR⟩ := P.realization.aug_right_position e
        simp only [he] at hR
        by_cases hu : u = 0
        · subst u
          have hp : (2*i)%2=0 := by omega
          refine ⟨2*i,by omega,by simp [hp],Or.inr ?_⟩
          rw [P.realization.target_occupied,ite_eq_left hp]
          exact mem_inter.mpr ⟨hR,mem_union_right _ (mem_image_of_mem _ hReq)⟩
        · have hu' : u = 1 := by fin_cases u <;> simp_all
          subst u
          have hp : (2*i+1)%2 ≠ 0 := by omega
          refine ⟨2*i+1,by omega,by simp,Or.inl ?_⟩
          rw [P.realization.source_occupied,ite_eq_right hp]
          exact mem_inter.mpr ⟨hR,mem_union_right _ (mem_image_of_mem _ hReq)⟩
  · rintro ⟨i,_,hu,hv⟩
    have hFromL (phase : Fin 2) (hL : v ∈ I.blocked (c,j,phase) ∪
        (@Finset.filter _ (fun e => e.1 = (c,j,phase)) (Classical.decPred _) univ).image P.realization.gL) :
        v ∈ I.blocked (c,j,phase) ∨
          ∃ e, e.1 = (c,j,phase) ∧ (P.realization.gL e = v ∨ P.realization.gR e = v) := by
      rcases mem_union.mp hL with h | h
      · exact Or.inl h
      · obtain ⟨e,he,hv⟩ := mem_image.mp h
        exact Or.inr ⟨e,(P.realization.requests_exact c j phase e).mp he,Or.inl hv⟩
    have hFromR (phase : Fin 2) (hR : v ∈ I.blocked (c,j,phase) ∪
        (@Finset.filter _ (fun e => e.1 = (c,j,phase)) (Classical.decPred _) univ).image P.realization.gR) :
        v ∈ I.blocked (c,j,phase) ∨
          ∃ e, e.1 = (c,j,phase) ∧ (P.realization.gL e = v ∨ P.realization.gR e = v) := by
      rcases mem_union.mp hR with h | h
      · exact Or.inl h
      · obtain ⟨e,he,hv⟩ := mem_image.mp h
        exact Or.inr ⟨e,(P.realization.requests_exact c j phase e).mp he,Or.inr hv⟩
    by_cases hp : i % 2 = 0
    · rw [ite_eq_left hp] at hu
      subst u
      rcases hv with hv | hv
      · rw [P.realization.source_occupied,ite_eq_left hp] at hv
        exact hFromL 0 (mem_inter.mp hv).2
      · rw [P.realization.target_occupied,ite_eq_left hp] at hv
        exact hFromR 0 (mem_inter.mp hv).2
    · rw [ite_eq_right hp] at hu
      subst u
      rcases hv with hv | hv
      · rw [P.realization.source_occupied,ite_eq_right hp] at hv
        exact hFromR 1 (mem_inter.mp hv).2
      · rw [P.realization.target_occupied,ite_eq_right hp] at hv
        exact hFromL 1 (mem_inter.mp hv).2

/-- A path arc retains the block, transition, and lane coordinates
even when another special factor repeats its endpoints. -/
abbrev SpecialFactorPort (h f ℓ n : ℕ) := ((Fin h × Fin f) × Fin (2*ℓ)) × Fin n

def PaletteSpecialFactorWitness.portSource (P : PaletteSpecialFactorWitness I)
    (j : Fin s) (e : SpecialFactorPort h f ℓ n) : V :=
  (P.realization.paths e.1.1 j).vertex e.1.2.val e.2

def PaletteSpecialFactorWitness.portTarget (P : PaletteSpecialFactorWitness I)
    (j : Fin s) (e : SpecialFactorPort h f ℓ n) : V :=
  (P.realization.paths e.1.1 j).vertex (e.1.2.val+1) e.2

/-- Even transitions realize the first color, and odd transitions
realize the second color. -/
def specialFactorPortPhase (e : SpecialFactorPort h f ℓ n) : Fin 2 :=
  if e.1.2.val % 2 = 0 then 0 else 1

private theorem canonical_step_positions_bijective (hf : 0 < f) (ht : 0 < 2*ℓ) (δ : Bool) :
    Function.Bijective (fun p : (Fin h × Fin f) × Fin (2*ℓ) =>
      (p.1.1, canonicalSpecialPosition hf ht p.1.2 (p.2.val+if δ then 1 else 0))) := by
  let e : ((Fin h × Fin f) × Fin (2*ℓ)) ≃ (Fin h × Fin (f*(2*ℓ))) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr finProdFinEquiv)
  cases δ
  · have he (p : (Fin h × Fin f) × Fin (2*ℓ)) :
        (p.1.1,canonicalSpecialPosition hf ht p.1.2 p.2.val) = e p :=
      Prod.ext rfl (canonicalSpecialPosition_of_lt hf ht p.1.2 p.2)
    exact (by simpa only [Bool.false_eq_true,ite_false,add_zero,he] using e.bijective)
  · let e' := e.trans ((Equiv.refl _).prodCongr (finRotate _))
    have he (p : (Fin h × Fin f) × Fin (2*ℓ)) :
        (p.1.1,canonicalSpecialPosition hf ht p.1.2 (p.2.val+1)) = e' p := by
      refine Prod.ext ?_ ?_
      · rfl
      change canonicalSpecialPosition hf ht p.1.2 (p.2.val+1) =
        finRotate _ (finProdFinEquiv (p.1.2,p.2))
      rw [canonicalSpecialPosition_succ,canonicalSpecialPosition_of_lt]
    exact (by simpa only [ite_true,he] using e'.bijective)

/-- Every core vertex has exactly one source occurrence and one
target occurrence in a special factor. -/
theorem PaletteSpecialFactorWitness.unique_ports (P : PaletteSpecialFactorWitness I)
    (j : Fin s) (v : V) (hv : v ∈ core) :
    (∃! e, P.portSource j e = v) ∧ (∃! e, P.portTarget j e = v) := by
  have hAll (δ : Bool) :
      ∃! e : SpecialFactorPort h f ℓ n,
        (P.realization.paths e.1.1 j).vertex (e.1.2.val+if δ then 1 else 0) e.2 = v := by
    let pos (p : (Fin h × Fin f) × Fin (2*ℓ)) := p.2.val+if δ then 1 else 0
    have hf : 0 < f := by have := I.hf; omega
    have ht : 0 < 2*ℓ := by have := I.hℓ; omega
    let idx (p : (Fin h × Fin f) × Fin (2*ℓ)) :=
      (p.1.1,canonicalSpecialPosition hf ht p.1.2 (pos p))
    have hIdx : Function.Bijective idx := canonical_step_positions_bijective (h := h) hf ht δ
    have hp (p : (Fin h × Fin f) × Fin (2*ℓ)) : pos p ≤ 2*ℓ := by
      have := p.2.isLt
      dsimp [pos]
      split <;> omega
    obtain ⟨cell,hCell⟩ := I.cluster_cover v hv
    obtain ⟨p,hpCell⟩ := hIdx.surjective cell
    have hV : v ∈ I.interval p.1 (pos p) := by change v ∈ I.clusters (idx p); simpa only [hpCell] using hCell
    let F := P.realization.paths p.1 j
    obtain ⟨k,hk⟩ := F.covers (pos p) (Nat.zero_le _) (hp p) v hV
    refine ⟨(p,k),hk,?_⟩
    rintro ⟨q,l⟩ hl
    have hQ : v ∈ I.clusters (idx q) := by
      change v ∈ I.interval q.1 (pos q)
      exact hl ▸ (P.realization.paths q.1 j).part _ (Nat.zero_le _) (hp q) l
    have he : q = p := hIdx.injective (by
      by_contra hn
      exact disjoint_left.mp (I.cluster_disjoint hn) hQ (show v ∈ I.clusters (idx p) from hV))
    subst q
    exact Prod.ext rfl (F.injective _ (Nat.zero_le _) (hp p) (hl.trans hk.symm))
  constructor
  · unfold portSource
    simpa only [Bool.false_eq_true,ite_false,add_zero] using hAll false
  · unfold portTarget
    simpa only [ite_true] using hAll true

/-- Each port leaves one shore and enters the other. Its phase
determines which shore it leaves. -/
theorem PaletteSpecialFactorWitness.port_shores (P : PaletteSpecialFactorWitness I)
    (j : Fin s) (e : SpecialFactorPort h f ℓ n) :
    if specialFactorPortPhase e = 0 then P.portSource j e ∈ A ∧ P.portTarget j e ∈ B
    else P.portSource j e ∈ B ∧ P.portTarget j e ∈ A := by
  let i := e.1.2.val
  let k := i/2
  have hi : i < 2*ℓ := e.1.2.isLt
  have hk : k < ℓ := by dsimp [k]; omega
  have hx : P.portSource j e ∈ I.interval e.1.1 i :=
    (P.realization.paths e.1.1 j).part i (Nat.zero_le _) hi.le e.2
  have hy : P.portTarget j e ∈ I.interval e.1.1 (i+1) :=
    (P.realization.paths e.1.1 j).part (i+1) (Nat.zero_le _) hi e.2
  by_cases hEven : i % 2 = 0
  · have h : 2*k = i := by dsimp [k]; omega
    have hp : specialFactorPortPhase e = 0 := ite_eq_left hEven
    rw [ite_eq_left hp]
    exact ⟨I.even_side e.1.1 k hk.le (by change _ ∈ I.interval _ _; rwa [h]),
      I.odd_side e.1.1 k hk (by change _ ∈ I.interval _ _; rwa [h])⟩
  · have h : 2*k+1 = i := by dsimp [k]; omega
    have hp : specialFactorPortPhase e ≠ 0 := by
      unfold specialFactorPortPhase
      rw [ite_eq_right hEven]
      decide
    rw [ite_eq_right hp]
    have h' : 2*(k+1) = i+1 := by omega
    exact ⟨I.odd_side e.1.1 k hk (by change _ ∈ I.interval _ _; rwa [h]),
      I.even_side e.1.1 (k+1) hk (by change _ ∈ I.interval _ _; rwa [h'])⟩

/-- The occupied ports identify the actual auxiliary arc occurrences
at a vertex, with the phase and interval of its augmented color. -/
theorem PaletteSpecialFactorWitness.auxiliary_port_iff (P : PaletteSpecialFactorWitness I)
    (c : Fin h × Fin f) (j : Fin s) (u : Fin 2) (v : V) :
    (v ∈ I.blocked (c,j,u) ∨
      ∃ a, a.1 = (c,j,u) ∧ (P.realization.gL a = v ∨ P.realization.gR a = v)) ↔
    ∃ e : SpecialFactorPort h f ℓ n, e.1.1 = c ∧ specialFactorPortPhase e = u ∧
      P.portSource j e ∈ P.realization.U c j e.1.2.val ∧
      (P.portSource j e = v ∨ P.portTarget j e = v) := by
  rw [P.occupied_phase_iff c j u v]
  constructor
  · rintro ⟨i,hi,hu,hOcc⟩
    let path := P.realization.paths c j
    rcases hOcc with hL | hR
    · have hAt : v ∈ I.interval c i := by
        rw [P.realization.source_occupied] at hL
        exact (mem_inter.mp hL).1
      obtain ⟨lane,hLane⟩ := path.covers i (Nat.zero_le _) hi.le v hAt
      let e : SpecialFactorPort h f ℓ n := ((c,⟨i,hi⟩),lane)
      refine ⟨e,rfl,hu,?_,Or.inl hLane⟩
      change path.vertex i lane ∈ P.realization.U c j i
      rwa [hLane]
    · have hAt : v ∈ I.interval c (i+1) := by
        rw [P.realization.target_occupied] at hR
        exact (mem_inter.mp hR).1
      obtain ⟨lane,hLane⟩ := path.covers (i+1) (Nat.zero_le _) hi v hAt
      let e : SpecialFactorPort h f ℓ n := ((c,⟨i,hi⟩),lane)
      exact ⟨e,rfl,hu,(P.realization.preserves_occupied c j i hi lane).mpr (hLane.symm ▸ hR),
        Or.inr hLane⟩
  · rintro ⟨⟨⟨c',i⟩,lane⟩,hC,hU,hAux,hInc⟩
    change c' = c at hC
    subst c'
    refine ⟨i.val,i.isLt,hU,?_⟩
    rcases hInc with he | he
    · exact Or.inl (he ▸ hAux)
    · exact Or.inr (he ▸ (P.realization.preserves_occupied c j i.val i.isLt lane).mp hAux)

/-- Each of the two phases of a spanning special factor gives one
incident port at every vertex of the retained core. -/
theorem PaletteSpecialFactorWitness.unique_phase_port (P : PaletteSpecialFactorWitness I)
    (j : Fin s) (v : V) (hv : v ∈ core) (u : Fin 2) :
    ∃! e : SpecialFactorPort h f ℓ n, specialFactorPortPhase e = u ∧
      (P.portSource j e = v ∨ P.portTarget j e = v) := by
  obtain ⟨⟨a,ha,hOnlyA⟩,⟨b,hb,hOnlyB⟩⟩ := P.unique_ports j v hv
  have hAB : specialFactorPortPhase a ≠ specialFactorPortPhase b := by
    intro he
    by_cases hzero : specialFactorPortPhase a = 0
    · have hA := P.port_shores j a
      have hB := P.port_shores j b
      rw [ite_eq_left hzero] at hA
      rw [ite_eq_left (he.symm.trans hzero)] at hB
      exact disjoint_left.mp I.side_disjoint (ha ▸ hA.1) (hb ▸ hB.2)
    · have hA := P.port_shores j a
      have hB := P.port_shores j b
      rw [ite_eq_right hzero] at hA
      rw [ite_eq_right (fun h => hzero (he.trans h))] at hB
      exact disjoint_left.mp I.side_disjoint (hb ▸ hB.2) (ha ▸ hA.1)
  have hU : specialFactorPortPhase a = u ∨ specialFactorPortPhase b = u := by
    generalize hA : specialFactorPortPhase a = x at hAB ⊢
    generalize hB : specialFactorPortPhase b = y at hAB ⊢
    fin_cases x <;> fin_cases y <;> fin_cases u <;> simp_all
  rcases hU with hU | hU
  · refine ⟨a,⟨hU,Or.inl ha⟩,?_⟩
    rintro e ⟨he,hs | ht⟩
    · exact hOnlyA e hs
    · exact (hAB (hU.trans (he.symm.trans (congrArg specialFactorPortPhase (hOnlyB e ht))))).elim
  · refine ⟨b,⟨hU,Or.inr hb⟩,?_⟩
    rintro e ⟨he,hs | ht⟩
    · exact (hAB ((congrArg specialFactorPortPhase (hOnlyA e hs)).symm.trans (he.trans hU.symm))).elim
    · exact hOnlyB e ht

/-- In one phase, the real filling arcs, the augmentation occurrences,
and the already selected colors contribute exactly one incidence
altogether at each retained vertex. -/
theorem PaletteSpecialFactorWitness.phase_degree_balance (P : PaletteSpecialFactorWitness I)
    (j : Fin s) (u : Fin 2) (v : V) (hv : v ∈ core) :
    let F := (univ : Finset (SpecialFactorPort h f ℓ n)).filter (fun e =>
      specialFactorPortPhase e = u ∧ P.portSource j e ∉ P.realization.U e.1.1 j e.1.2.val ∧
      (P.portSource j e = v ∨ P.portTarget j e = v))
    let E := univ.filter (fun a => a.1.2 = (j,u) ∧
      (P.realization.gL a = v ∨ P.realization.gR a = v))
    let C := (univ : Finset (Fin h × Fin f)).filter (fun c => v ∈ I.blocked (c,j,u))
    F.card+E.card+C.card = 1 := by
  intro F E C
  obtain ⟨e,⟨hPhase,hInc⟩,hUnique⟩ := P.unique_phase_port j v hv u
  let c := e.1.1
  have hFix (b : Fin h × Fin f) (hb : v ∈ I.blocked (b,j,u) ∨
      ∃ a, a.1 = (b,j,u) ∧ (P.realization.gL a = v ∨ P.realization.gR a = v)) :
      b = c ∧ P.portSource j e ∈ P.realization.U c j e.1.2.val := by
    obtain ⟨e',hBlock,hState,hAux,hI⟩ := (P.auxiliary_port_iff b j u v).mp hb
    have he : e' = e := hUnique e' ⟨hState,hI⟩
    subst e'
    have hb : b = c := hBlock.symm
    exact ⟨hb,by rwa [← hb]⟩
  have hBlocked (a) (ha : a ∈ E) : c = a.1.1 ∧ v ∉ I.blocked (c,j,u) := by
    obtain ⟨hTag,hEnd⟩ := (mem_filter.mp ha).2
    have hAll : a.1 = (a.1.1,j,u) := Prod.ext rfl hTag
    have heq := (hFix a.1.1 (Or.inr ⟨a,hAll,hEnd⟩)).1
    have hNot : v ∉ I.blocked (a.1.1,j,u) := by
      have hA := P.realization.aug_edges a
      change _ ∧ P.realization.gL a ∉ I.blocked a.1 ∧ P.realization.gR a ∉ I.blocked a.1 at hA
      rw [hAll] at hA
      exact hEnd.elim (fun hh => hh ▸ hA.2.1) (fun hh => hh ▸ hA.2.2)
    exact ⟨heq.symm,heq ▸ hNot⟩
  by_cases hAux : P.portSource j e ∈ P.realization.U c j e.1.2.val
  · have hF : F = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hTag,hNon,hAt⟩ := (mem_filter.mp hp).2
      have he := hUnique p ⟨hTag,hAt⟩
      exact hNon (he.symm ▸ hAux)
    have hCovered := (P.auxiliary_port_iff c j u v).mpr ⟨e,rfl,hPhase,hAux,hInc⟩
    rcases hCovered with hSelected | ⟨a,hTag,hEnd⟩
    · have hC : C = {c} := by
        ext b
        simp only [mem_singleton]
        exact ⟨fun hb => (hFix b (Or.inl (mem_filter.mp hb).2)).1,
          fun hb => mem_filter.mpr ⟨mem_univ _,hb.symm ▸ hSelected⟩⟩
      have hE : E = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr (fun a ha => (hBlocked a ha).2 hSelected)
      simp [hF,hC,hE]
    · have ha : a ∈ E := mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd hTag,hEnd⟩
      have hE : E = {a} := by
        ext b
        simp only [mem_singleton]
        constructor
        · intro hb
          have hEq₁ := (hBlocked b hb).1
          obtain ⟨hbTag,hbEnd⟩ := (mem_filter.mp hb).2
          have hbAll : b.1 = (c,j,u) := Prod.ext hEq₁.symm hbTag
          exact P.augmentation_unique_incidence b a (hbAll.trans hTag.symm) v hbEnd hEnd
        · intro he
          exact he.symm ▸ ha
      have hC : C = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        have h := (mem_filter.mp hb).2
        have he := (hFix b (Or.inl h)).1
        exact (hBlocked a ha).2 (he ▸ h)
      simp [hF,hC,hE]
  · have hF : F = {e} := by
      ext p
      simp only [mem_singleton]
      exact ⟨fun hp => hUnique p ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2.2⟩,
        fun h => h.symm ▸ mem_filter.mpr ⟨mem_univ _,hPhase,hAux,hInc⟩⟩
    have hE : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hTag,hEnd⟩ := (mem_filter.mp ha).2
      exact hAux (hFix a.1.1 (Or.inr ⟨a,Prod.ext rfl hTag,hEnd⟩)).2
    have hC : C = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact hAux (hFix b (Or.inl (mem_filter.mp hb).2)).2
    simp [hF,hE,hC]

end OverfullWork.ChenShan
