module

public import OverfullWork.ChenShanSpecialFactorPorts

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {h f ℓ s n : ℕ} {core A B : Finset V} {D G : Digraph V}
variable {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}

abbrev PaletteSpecialFactorWitness.Augmentation (P : PaletteSpecialFactorWitness I) :=
  ScheduledAugmentationRequest (fun j => embeddedAugmentationMatrix
    (canonicalAugmentationLeft j.1 j.2.2) (canonicalAugmentationRight j.1) (P.matrix j))

abbrev PaletteSpecialFactorWitness.Filling (P : PaletteSpecialFactorWitness I) :=
  {p : Fin s × SpecialFactorPort h f ℓ n //
    P.portSource p.1 p.2 ∉ P.realization.U p.2.1.1 p.1 p.2.1.2.val}

def PaletteSpecialFactorWitness.realEdge (P : PaletteSpecialFactorWitness I) :
    P.Augmentation ⊕ P.Filling → Sym2 V
  | .inl a => s(P.realization.gL a,P.realization.gR a)
  | .inr p => s(P.portSource p.1.1 p.1.2,P.portTarget p.1.1 p.1.2)

private theorem PaletteSpecialFactorWitness.filling_adj (P : PaletteSpecialFactorWitness I)
    (p : P.Filling) :
    (specialPathFillingArcs (P.realization.paths p.1.2.1.1 p.1.1)
      (P.realization.U p.1.2.1.1 p.1.1 p.1.2.1.2.val) p.1.2.1.2.val).Adj
      (P.portSource p.1.1 p.1.2) (P.portTarget p.1.1 p.1.2) :=
  ⟨p.1.2.2,rfl,rfl,p.2⟩

theorem PaletteSpecialFactorWitness.realEdge_range (P : PaletteSpecialFactorWitness I) :
    Set.range P.realEdge = P.realEdges := by
  ext e
  constructor
  · rintro ⟨a,rfl⟩
    cases a with
    | inl a => exact Or.inl ⟨a,rfl⟩
    | inr p => exact Or.inr ⟨_,_,_,_,_,P.filling_adj p,rfl⟩
  · rintro (⟨a,rfl⟩ | ⟨c,j,i,x,y,⟨k,rfl,rfl,hk⟩,rfl⟩)
    · exact ⟨.inl a,rfl⟩
    · exact ⟨.inr ⟨(j,((c,i),k)),hk⟩,rfl⟩

theorem PaletteSpecialFactorWitness.realEdge_nondiagonal (P : PaletteSpecialFactorWitness I)
    (e : P.Augmentation ⊕ P.Filling) : ¬ (P.realEdge e).IsDiag := by
  have hNe {x y : V} (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
    fun he => disjoint_left.mp I.side_disjoint hx (he.symm ▸ hy)
  cases e with
  | inl a =>
    rw [realEdge,Sym2.mk_isDiag_iff]
    exact hNe (P.augmentation_endpoints a).1 (P.augmentation_endpoints a).2
  | inr p =>
    rw [realEdge,Sym2.mk_isDiag_iff]
    have hp := P.port_shores p.1.1 p.1.2
    split at hp
    · exact hNe hp.1 hp.2
    · exact (hNe hp.2 hp.1).symm

/-- The physical edge identifies a unique augmentation or filling occurrence. -/
theorem PaletteSpecialFactorWitness.realEdge_injective (P : PaletteSpecialFactorWitness I) :
    Function.Injective P.realEdge := by
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (P.realization.aug_fresh hab)
    | inr p => exact (P.realization.reserves_disjoint a _ _ _ _ _ (P.filling_adj p) hab).elim
  | inr p =>
    cases b with
    | inl b => exact (P.realization.reserves_disjoint b _ _ _ _ _ (P.filling_adj p) hab.symm).elim
    | inr q =>
      have hKey := P.realization.fill_fresh (p.1.2.1,p.1.1) (q.1.2.1,q.1.1)
        _ _ _ _ (P.filling_adj p) (P.filling_adj q) hab
      have hSteps := congrArg Prod.fst hKey
      have hRound : p.1.1 = q.1.1 := congrArg Prod.snd hKey
      have hPhase : specialFactorPortPhase p.1.2 = specialFactorPortPhase q.1.2 := by
        unfold specialFactorPortPhase
        rw [congrArg Prod.snd hSteps]
      change s(P.portSource p.1.1 p.1.2,P.portTarget p.1.1 p.1.2) =
        s(P.portSource q.1.1 q.1.2,P.portTarget q.1.1 q.1.2) at hab
      rcases (Sym2.mk_eq_mk_iff
        (p := (P.portSource p.1.1 p.1.2,P.portTarget p.1.1 p.1.2))
        (q := (P.portSource q.1.1 q.1.2,P.portTarget q.1.1 q.1.2))).mp hab with
        hDirect | hReverse
      · have hCore : P.portSource p.1.1 p.1.2 ∈ core := by
          apply I.cluster_in_core
          exact (P.realization.paths p.1.2.1.1 p.1.1).part _ (Nat.zero_le _) p.1.2.1.2.isLt.le p.1.2.2
        obtain ⟨e,_,he⟩ := (P.unique_ports p.1.1 _ hCore).1
        have hp := he p.1.2 rfl
        have hq : q.1.2 = e := by
          apply he
          exact (congrArg (fun j => P.portSource j q.1.2) hRound).trans
            (congrArg Prod.fst hDirect).symm
        exact congrArg Sum.inr (Subtype.ext (Prod.ext hRound (hp.trans hq.symm)))
      · have h₁ := P.port_shores p.1.1 p.1.2
        have h₂ := P.port_shores q.1.1 q.1.2
        rw [hPhase] at h₁
        have he : P.portSource p.1.1 p.1.2 = P.portTarget q.1.1 q.1.2 :=
          congrArg Prod.fst hReverse
        by_cases hz : specialFactorPortPhase q.1.2 = 0 <;> simp only [hz,ite_true,ite_false] at h₁ h₂
        · exact (disjoint_left.mp I.side_disjoint h₁.1 (he.symm ▸ h₂.2)).elim
        · exact (disjoint_left.mp I.side_disjoint (he.symm ▸ h₂.2) h₁.1).elim

end OverfullWork.ChenShan
