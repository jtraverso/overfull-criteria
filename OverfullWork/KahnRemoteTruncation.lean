module

public import OverfullWork.KahnCompetitorInfluence

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- Removing remote bans and remote assigned vertices leaves the
local round support unchanged. The two underlying supports are
already allowed to differ outside the neighborhood. -/
theorem filteredRoundSupport_agreeNear_of_remote (G : SimpleGraph V) (v : V) (r : ℕ)
    (U W H R F B : Finset G.edgeSet) (localBlocked : V → Prop)
    (hNear : AgreeNear G v r U W) (hRemote : RemoteFrom G v (r+1) R)
    (hF : F ⊆ R) (hB : B ⊆ R) :
    AgreeNear G v r
      (filteredRoundSupport G U (H ∪ B) (fun z => localBlocked z ∨ blockedBy G F z))
      (filteredRoundSupport G W H localBlocked) := by
  intro u hu e heu
  have hEndpoint := endpoints_close G v u r e heu hu
  have hNo : e ∉ B := fun h => (not_le_of_gt (hEndpoint u heu)) (hRemote e (hB h) u heu)
  have hBlock (z : V) (hz : z ∈ e.val) : ¬ blockedBy G F z := by
    rintro ⟨f,hf,hzf⟩
    exact (not_le_of_gt (hEndpoint z hz)) (hRemote f (hF hf) z hzf)
  have hSame : (∀ z ∈ e.val, ¬ (localBlocked z ∨ blockedBy G F z)) ↔
      (∀ z ∈ e.val, ¬ localBlocked z) := by
    constructor
    · exact fun h z hz hl => h z hz (Or.inl hl)
    · exact fun h z hz => not_or.mpr ⟨h z hz,hBlock z hz⟩
  simp only [filteredRoundSupport,mem_filter,mem_union,hNo,or_false,hSame,hNear u hu e heu]

/-- A truncated marginal in the full round equals the one in the
round with remote samples removed. In the residual input, the
frozen present edges and frozen absent edges both lie in the
remote set. Remote occupied edges and remotely assigned vertices
have no effect on the two truncated deletion recurrences. -/
theorem truncatedMarginal_eq_of_remote_round (G : SimpleGraph V)
    (a : G.edgeSet → ℝ) (r : ℕ) (U H R F₀ B₀ F B : Finset G.edgeSet)
    (localBlocked : V → Prop) (e : G.edgeSet) (v : V) (hv : v ∈ e.val)
    (hRemote : ∀ u ∈ e.val, RemoteFrom G u (r+2) R)
    (hF₀ : F₀ ⊆ R) (hB₀ : B₀ ⊆ R) (hF : F ⊆ R) (hB : B ⊆ R) :
    truncatedMarginal G a r
      (filteredRoundSupport G U (H ∪ B) (fun z => localBlocked z ∨ blockedBy G F z)) e v =
    truncatedMarginal G a r
      (filteredRoundSupport G (residual (edgeConflict G) (U \ B₀) F₀) H localBlocked) e v := by
  let T := filteredRoundSupport G U (H ∪ B) (fun z => localBlocked z ∨ blockedBy G F z)
  let W := filteredRoundSupport G (residual (edgeConflict G) (U \ B₀) F₀) H localBlocked
  have hNear (u : V) (hu : u ∈ e.val) : AgreeNear G u (r+1) T W := by
    have hFar := hRemote u hu
    have hF' : RemoteFrom G u (r+1+1) (F₀ ∪ B₀) :=
      fun f hf => hFar f (union_subset hF₀ hB₀ hf)
    exact filteredRoundSupport_agreeNear_of_remote G u (r+1) U _ H R F B localBlocked
      (agreeNear_residual_of_remote G u (r+1) U F₀ B₀ hF') hFar hF hB
  have hW : oppositeEndpoint G e v ∈ e.val := by
    simp only [oppositeEndpoint,hv,dite_eq_left]
    exact Sym2.other_mem hv
  have hSmall (u : V) (hu : u ∈ e.val) : AgreeNear G u r T W := by
    intro x hx f hf
    apply hNear u hu x _ f hf
    exact hx.trans_le (by exact_mod_cast Nat.le_succ r)
  exact truncatedMarginal_eq_of_agreeNear G a r T W e v
    (hNear v hv v (by simp) e hv) (hSmall v hv) (hSmall _ hW)

end OverfullWork.Kahn
