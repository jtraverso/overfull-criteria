module

public import OverfullWork.ChenShanOrdinaryProtectedMatching
public import OverfullWork.ChenShanOrdinaryRepairMargins
public import OverfullWork.ChenShanOrdinaryReserveDeletion

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u

set_option maxHeartbeats 600000 in
/-- Complete one preliminary matching with the available reserve,
while preserving all pairs in a small closed set. Both the omission
tolerance and the reserve cost per hole are fixed before the graph. -/
theorem exists_ordinary_protected_repair_with_linear_budget (ν τ α : ℝ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : 0 < τ) (hτCap : τ ≤ 1/16)
    (hα : 0 < α) (hτDegree : τ ≤ α/96) :
    ∃ (δ L : ℝ) (N : ℕ), 0 < δ ∧ 0 < L ∧
      ∀ {V : Type u} [Fintype V]
        (G R : SimpleGraph V) [DecidableRel R.Adj] (M : G.Subgraph)
        (D : Finset V) (b : ℕ),
        N ≤ Fintype.card V → Even (Fintype.card V) → M.IsMatching →
        (D : Set V) ⊆ M.verts → (∀ x y, M.Adj x y → (x ∈ D ↔ y ∈ D)) →
        (D.card:ℝ) ≤ (Fintype.card V:ℝ)/2 →
        (D.card:ℝ) ≤ ν*(Fintype.card V:ℝ)/2 →
        M.vertsᶜ.ncard ≤ b → (b:ℝ) ≤ δ*Fintype.card V →
        (∀ x y, M.Adj x y → ¬ R.Adj x y) →
        ExpandsInside R ν τ univ → (∀ v, α*(Fintype.card V:ℝ) ≤ R.degree v) →
        ∃ Q : (G ⊔ R).Subgraph, Q.IsPerfectMatching ∧
          (∀ x y, Q.Adj x y → (x ∈ D → M.Adj x y)) ∧
          (Nat.card (R ⊓ Q.spanningCoe).edgeSet:ℝ) ≤ L*b := by
  obtain ⟨δ,L,N,hδ,hL,hRepair⟩ := exists_ordinary_reserve_repair_with_linear_budget.{u}
    (ν/2) (2*τ) (α/2) (by positivity) (by linarith only [hντ,hτ])
    (by positivity) (by linarith only [hτCap]) (by positivity) (by linarith only [hτDegree])
  refine ⟨δ/2,L,2*N,by positivity,hL,?_⟩
  intro V _ G R _ M D b hN hEven hM hD hClosed hDHalf hDLoss hHoles hSmall hSeparate hRob hDegree
  let W := (D : Set V)ᶜ
  let F := G.induce W
  let H := R.induce W
  let _ : DecidableEq ↥W := fun x y => Classical.propDecidable (x = y)
  let hDec : DecidableRel H.Adj := fun x y => Classical.propDecidable (H.Adj x y)
  let _ : DecidableRel H.Adj := hDec
  let e : ↥W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hImage : (univ : Finset ↥W).map e = Dᶜ := by
    ext v
    exact ⟨fun hv => by obtain ⟨w,_,rfl⟩ := mem_map.mp hv; exact mem_compl.mpr w.property,
      fun hv => mem_map.mpr ⟨⟨v,mem_compl.mp hv⟩,mem_univ _,rfl⟩⟩
  have hCard : Fintype.card ↥W = Dᶜ.card := by
    simpa only [card_map,card_univ] using congrArg Finset.card hImage
  have hComp : (D.card:ℝ)+(Dᶜ.card:ℝ) = Fintype.card V := by
    exact_mod_cast card_add_card_compl D
  have hRetain : (Fintype.card V:ℝ)/2 ≤ Dᶜ.card := by linarith only [hDHalf,hComp]
  have hW : N ≤ Fintype.card ↥W := by
    rw [hCard]
    have h := (show (2:ℝ)*(N:ℝ) ≤ Fintype.card V by exact_mod_cast hN)
    exact_mod_cast (show (N:ℝ) ≤ Dᶜ.card by linarith only [h,hRetain])
  obtain ⟨M',hM',hHoles',hMAdj,hParity⟩ :=
    ordinary_restrict_matching_away_from_protected G M hM D hD hClosed
  obtain ⟨hHRob,hHDeg⟩ := ordinary_reserve_induce_complement_after_deletion R R D ν τ α
    hν.le hτ.le (by linarith only [hτCap]) (by linarith only [hτDegree,hντ,hα])
    hRetain hDLoss (fun _ => by simp [sdiff_self]; positivity) hRob hDegree
  have hb : (b:ℝ) ≤ δ*(Fintype.card ↥W:ℝ) := by
    rw [hCard]
    have h := mul_le_mul_of_nonneg_left hRetain hδ.le
    linarith only [hSmall,h]
  have hSep (x y : W) (h : M'.Adj x y) : ¬ H.Adj x y :=
    hSeparate x.val y.val ((hMAdj x y).mp h)
  obtain ⟨Q,hQ,_,hCount⟩ := @hRepair ↥W (inferInstance : Fintype ↥W) F H hDec M' b hW (hParity hEven) hM' (hHoles'.trans_le hHoles)
    hb hSep hHRob hHDeg
  let Q' : ((G ⊔ R).induce W).Subgraph := Q
  have hQ' : Q'.IsPerfectMatching := hQ
  have hCount' : (Nat.card (H ⊓ Q'.spanningCoe).edgeSet:ℝ) ≤ L*b := hCount
  obtain ⟨P,hP,hProtected,hUse⟩ :=
    ordinary_extend_protected_reserve_budget G R M hM hSeparate D hD hClosed Q' hQ'
  exact ⟨P,hP,hProtected,(by exact_mod_cast hUse :
    (Nat.card (R ⊓ P.spanningCoe).edgeSet:ℝ) ≤ (Nat.card (H ⊓ Q'.spanningCoe).edgeSet:ℝ)).trans hCount'⟩

end OverfullWork.ChenShan
