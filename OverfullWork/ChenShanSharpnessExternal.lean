module

public import OverfullWork.ChenShanSharpnessCuts

@[expose] public section

namespace OverfullWork.ChenShan.PetersenSharpness

open Finset SimpleGraph OddCutDeficit
open scoped Classical

/-- The physical edges outside the four cliques, indexed by the path,
central cycle, and the sets of spoke copies. -/
abbrev ExternalIndex (k : ℕ) := Fin 3 ⊕ (Pent ⊕ (Fin 4 × Fin (k-2)))

def linkLeft (i : Fin 3) : Fin 4 := ⟨i.val,by omega⟩
def linkRight (i : Fin 3) : Fin 4 := ⟨i.val+1,by omega⟩

def externalEnds {k : ℕ} (hk : 3 ≤ k) : ExternalIndex k → SharpnessVertex k × SharpnessVertex k
  | .inl i => (.inl (linkLeft i,⟨1,by omega⟩),.inl (linkRight i,⟨0,by omega⟩))
  | .inr (.inl i) => (.inr i,.inr (i+2))
  | .inr (.inr (i,j)) => (.inl (i,⟨j.val+2,by have := j.isLt; omega⟩),.inr (cliqueCenter i))

theorem externalEnds_adj {k : ℕ} (hk : 3 ≤ k) (i : ExternalIndex k) :
    (sharpnessGraph k).Adj (externalEnds hk i).1 (externalEnds hk i).2 := by
  rcases i with i | (i | ⟨i,j⟩)
  · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
  · exact Or.inl rfl
  · exact ⟨rfl,by simp [externalEnds]⟩

theorem externalEnds_edge_injective {k : ℕ} (hk : 3 ≤ k) :
    Function.Injective (fun i : ExternalIndex k => s((externalEnds hk i).1,(externalEnds hk i).2)) := by
  have hCycle : ∀ i j : Pent, i = j+2 → i+2 ≠ j := by decide
  rintro (i | (i | ⟨i,p⟩)) (j | (j | ⟨j,q⟩)) he <;>
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  all_goals
    first
    | exact congrArg Sum.inl (Fin.ext (congrArg (fun x : Fin 4 × Fin k => x.1.val) (Sum.inl.inj h₁)))
    | exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inr.inj h₁)
    | exact (hCycle i j (Sum.inr.inj h₁) (Sum.inr.inj h₂)).elim
    | exact (Nat.one_ne_zero (congrArg (fun x : Fin 4 × Fin k => x.2.val) (Sum.inl.inj h₁))).elim
    | (cases h₁ <;> done)
    | (cases h₂ <;> done)
    | (have hi := congrArg Prod.fst (Sum.inl.inj h₁)
       have hp := congrArg (fun z : Fin 4 × Fin k => z.2.val) (Sum.inl.inj h₁)
       change i = j at hi
       change p.val+2 = q.val+2 at hp
       have hq : p = q := Fin.ext (by omega)
       exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext hi hq))

/-- Every edge is either internal to one clique or has the indicated
physical index. This identifies the external edges used in contraction. -/
theorem sharpness_edge_internal_or_external {k : ℕ} (hk : 3 ≤ k)
    {x y : SharpnessVertex k} (h : (sharpnessGraph k).Adj x y) :
    (∃ (i : Fin 4) (v w : Fin k), x = .inl (i,v) ∧ y = .inl (i,w)) ∨
      ∃ a : ExternalIndex k, s((externalEnds hk a).1,(externalEnds hk a).2) = s(x,y) := by
  have hLink {u v : Fin 4 × Fin k} (h : forwardLink u v) :
      ∃ a : ExternalIndex k, s((externalEnds hk a).1,(externalEnds hk a).2) =
        s((Sum.inl u : SharpnessVertex k),.inl v) := by
    have hv := v.1.isLt
    let i : Fin 3 := ⟨u.1.val,by have := h.1; omega⟩
    have hu : linkLeft i = u.1 := rfl
    have hV : linkRight i = v.1 := Fin.ext h.1
    refine ⟨.inl i,Sym2.eq_iff.mpr (Or.inl ⟨?_,?_⟩)⟩
    · exact congrArg Sum.inl (Prod.ext hu (Fin.ext h.2.1.symm))
    · exact congrArg Sum.inl (Prod.ext hV (Fin.ext h.2.2.symm))
  have hSpoke {u : Fin 4 × Fin k} {i : Pent} (hi : cliqueCenter u.1 = i) (hu : 2 ≤ u.2.val) :
      ∃ a : ExternalIndex k, s((externalEnds hk a).1,(externalEnds hk a).2) =
        s((Sum.inl u : SharpnessVertex k),.inr i) := by
    let j : Fin (k-2) := ⟨u.2.val-2,by have := u.2.isLt; omega⟩
    refine ⟨.inr (.inr (u.1,j)),Sym2.eq_iff.mpr (Or.inl ⟨?_,congrArg Sum.inr hi⟩)⟩
    apply congrArg Sum.inl
    exact Prod.ext rfl (Fin.ext (by change j.val+2 = u.2.val; dsimp [j]; omega))
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rcases h with h | h | h
      · exact Or.inl ⟨x.1,x.2,y.2,rfl,congrArg (fun i : Fin 4 => (Sum.inl (i,y.2) : SharpnessVertex k)) h.1.symm⟩
      · exact Or.inr (hLink h)
      · obtain ⟨a,ha⟩ := hLink h
        exact Or.inr ⟨a,ha.trans Sym2.eq_swap⟩
    | inr y => exact Or.inr (hSpoke h.1 h.2)
  | inr x =>
    cases y with
    | inl y =>
      obtain ⟨a,ha⟩ := hSpoke h.1 h.2
      exact Or.inr ⟨a,ha.trans Sym2.eq_swap⟩
    | inr y =>
      rcases h with rfl | h
      · exact Or.inr ⟨.inr (.inl x),rfl⟩
      · subst x
        exact Or.inr ⟨.inr (.inl y),Sym2.eq_swap⟩

/-- The number of selected indexed external edges crossing a cut is
bounded by the physical crossing count. -/
theorem external_occurrences_le_cut {k : ℕ} (hk : 3 ≤ k)
    (S : Finset (SharpnessVertex k)) (T : Finset (ExternalIndex k))
    (hCross : ∀ i ∈ T, let e := externalEnds hk i
      (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)) :
    T.card ≤ cutEdges (sharpnessGraph k) S := by
  let G := sharpnessGraph k
  let f (i : ↥T) : ↥(crossingEdges G S) :=
    let e := externalEnds hk i.val
    have he : G.Adj e.1 e.2 := externalEnds_adj hk i.val
    if h : e.1 ∈ S then
      have hOut := ((hCross i.val i.property).resolve_right (fun hc => hc.1 h)).2
      ⟨e,mem_filter.mpr ⟨mem_product.mpr ⟨h,mem_compl.mpr hOut⟩,he⟩⟩
    else
      have hIn := ((hCross i.val i.property).resolve_left (fun hc => h hc.1)).2
      ⟨(e.2,e.1),mem_filter.mpr ⟨mem_product.mpr ⟨hIn,mem_compl.mpr h⟩,he.symm⟩⟩
  have hEdge (i : ↥T) :
      s((f i).val.1,(f i).val.2) = s((externalEnds hk i.val).1,(externalEnds hk i.val).2) := by
    by_cases h : (externalEnds hk i.val).1 ∈ S
    · simp only [f,dite_eq_left h]
    · simp only [f,dite_eq_right h]
      exact Sym2.eq_swap
  have hInj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply externalEnds_edge_injective hk
    change s((externalEnds hk i.val).1,(externalEnds hk i.val).2) =
      s((externalEnds hk j.val).1,(externalEnds hk j.val).2)
    rw [← hEdge i,← hEdge j,h]
  simpa only [Fintype.card_coe,cutEdges,G] using Fintype.card_le_of_injective f hInj

end OverfullWork.ChenShan.PetersenSharpness
