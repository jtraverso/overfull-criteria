module

public import OverfullWork.ChenShanPairedCut
public import Mathlib.Logic.Equiv.Bool
public import OverfullWork.ChenShanInducedTutte

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore
open scoped Classical

universe u

variable {V : Type u} [Fintype V]

/-- A matching on an even vertex set extends to a partition into pairs.
The additional pairs are exactly the pairs of uncovered vertices. -/
theorem exists_pairing_extending_ordinary_matching (G : SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsMatching) (m : ℕ) (hEven : Fintype.card V = 2*m) :
    ∃ (e : (Fin m × Bool) ≃ V),
      (∀ v w, M.Adj v w → ∃ i : Fin m, ∃ b : Bool, v = e (i,b) ∧ w = e (i,!b)) ∧
      (∀ i : Fin m, M.Adj (e (i,false)) (e (i,true)) ∨
        (e (i,false) ∉ M.verts ∧ e (i,true) ∉ M.verts)) := by
  classical
  let E := M.edgeSet
  have hEnds (f : E) : ∃ v w, f.val = s(v,w) ∧ M.Adj v w := by
    obtain ⟨⟨v,w⟩,hf⟩ := f
    exact ⟨v,w,rfl,hf⟩
  choose left right hEdge hAdj using hEnds
  let ends (f : E × Bool) := if f.2 then right f.1 else left f.1
  have hInj : Function.Injective ends := by
    rintro ⟨e,b⟩ ⟨f,c⟩ he
    have hFor (g : E) (a : Bool) :
        M.Adj (ends (g,a)) (ends (g,!a)) := by
      cases a
      · exact hAdj g
      · exact M.adj_symm (hAdj g)
    have hPairs :
        s(ends (e,b),ends (e,!b)) = s(ends (f,c),ends (f,!c)) :=
      congrArg₂ (fun x y => s(x,y)) he (hM.eq_of_adj_left (hFor e b) (he.symm ▸ hFor f c))
    have hKey (g : E) (a : Bool) : s(ends (g,a),ends (g,!a)) = g.val := by
      cases a
      · exact (hEdge g).symm
      · exact (Sym2.eq_swap).trans (hEdge g).symm
    have hef : e = f := Subtype.ext ((hKey e b).symm.trans (hPairs.trans (hKey f c)))
    subst f
    have hbc : b = c := by
      cases b <;> cases c
      · rfl
      · exact ((hAdj e).ne he).elim
      · exact ((hAdj e).ne he.symm).elim
      · rfl
    exact Prod.ext rfl hbc
  let p₀ : E × Bool ↪ V := ⟨ends,hInj⟩
  let t := Fintype.card E
  let q := (Fintype.equivFin E).symm
  let p : (Fin t × Bool) ↪ V :=
    ((q.prodCongr (Equiv.refl Bool)).toEmbedding).trans p₀
  have ht : t ≤ m := by
    have h := Fintype.card_le_of_injective p p.injective
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,hEven] at h
    omega
  obtain ⟨e,he⟩ := PairedPartition.exists_pairing_extending hEven ht p
  have hIndex (f : E) (b : Bool) :
      e (Fin.castLE ht (q.symm f),b) = ends (f,b) := by
    rw [he]
    change ends (q (q.symm f),b) = ends (f,b)
    rw [q.apply_symm_apply]
  have hLocate (v w : V) (hvw : M.Adj v w) :
      ∃ i : Fin m, ∃ b : Bool, v = e (i,b) ∧ w = e (i,!b) := by
    let f : E := ⟨s(v,w),hvw⟩
    let i := Fin.castLE ht (q.symm f)
    rcases Sym2.eq_iff.mp (hEdge f) with h | h
    · exact ⟨i,false,h.1.trans (hIndex f false).symm,h.2.trans (hIndex f true).symm⟩
    · exact ⟨i,true,h.1.trans (hIndex f true).symm,h.2.trans (hIndex f false).symm⟩
  refine ⟨e,hLocate,fun i => ?_⟩
  by_cases h : M.Adj (e (i,false)) (e (i,true))
  · exact Or.inl h
  · right
    have hMate (b : Bool) (hb : e (i,b) ∈ M.verts) : M.Adj (e (i,b)) (e (i,!b)) := by
      obtain ⟨w,hw,_⟩ := hM hb
      obtain ⟨j,c,he₁,he₂⟩ := hLocate _ _ hw
      have eq : (i,b) = (j,c) := e.injective he₁
      have hij : i = j := congrArg Prod.fst eq
      have hbc : b = c := congrArg Prod.snd eq
      rw [← hij,← hbc] at he₂
      exact he₂ ▸ hw
    exact ⟨fun hx => h (hMate false hx),fun hx => h (M.adj_symm (hMate true hx))⟩

omit [Fintype V] in
/-- Remove the partners of protected vertices along with the vertices
themselves. The removed set costs at most twice the size of the
protected set and contains only matched vertices. -/
theorem exists_matching_closed_protected_set (G : SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsMatching) (Z : Finset V) (hZ : (Z : Set V) ⊆ M.verts) :
    ∃ D : Finset V, Z ⊆ D ∧ D.card ≤ 2*Z.card ∧ (D : Set V) ⊆ M.verts ∧
      (∀ v w, M.Adj v w → (v ∈ D ↔ w ∈ D)) := by
  classical
  let mate (v : V) := if h : v ∈ M.verts then (hM h).choose else v
  have hMate (v : V) (hv : v ∈ M.verts) : M.Adj v (mate v) := by
    simpa only [mate,dite_eq_left hv] using (hM hv).choose_spec.1
  let D := Z ∪ Z.image mate
  refine ⟨D,subset_union_left,?_,?_,fun v w hvw => ?_⟩
  · exact (card_union_le _ _).trans (by have h := card_image_le (s := Z) (f := mate); omega)
  · intro v hv
    rcases mem_union.mp hv with hz | hz
    · exact hZ hz
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact M.edge_vert (M.adj_symm (hMate w (hZ hw)))
  · have closed (x y : V) (hxy : M.Adj x y) (hx : x ∈ D) : y ∈ D := by
      rcases mem_union.mp hx with hz | hz
      · have h := hM.eq_of_adj_left (hMate x (hZ hz)) hxy
        exact mem_union_right _ (mem_image.mpr ⟨x,hz,h⟩)
      · obtain ⟨a,ha,he⟩ := mem_image.mp hz
        have h := hM.eq_of_adj_left (M.adj_symm (he ▸ hMate a (hZ ha))) hxy
        exact mem_union_left _ (h ▸ ha)
    exact ⟨closed v w hvw,closed w v (M.adj_symm hvw)⟩

/-- A paired cut turns the preliminary matching into a bijection of
the two shores, with exactly the uncovered pairs marked as holes. -/
theorem matching_shore_equiv_of_paired_cut (G : SimpleGraph V) (M : G.Subgraph)
    {m : ℕ} (e : (Fin m × Bool) ≃ V) (A : Finset V)
    (hCut : ∀ i, e (i,false) ∈ A ↔ e (i,true) ∈ Aᶜ)
    (hMatching : ∀ i, M.Adj (e (i,false)) (e (i,true)) ∨
      (e (i,false) ∉ M.verts ∧ e (i,true) ∉ M.verts)) :
    ∃ f : ↥A ≃ ↥Aᶜ, ∀ x : ↥A, M.Adj x.val (f x).val ∨
      (x.val ∉ M.verts ∧ (f x).val ∉ M.verts) := by
  let flip := e.symm.trans (((Equiv.refl (Fin m)).prodCongr Equiv.boolNot).trans e)
  have hFlip (i : Fin m) (b : Bool) : flip (e (i,b)) = e (i,!b) := by
    simp only [flip, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
    rfl
  have hSide (v : V) : v ∈ A ↔ flip v ∈ Aᶜ := by
    obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective v
    rw [hFlip]
    cases b
    · exact hCut i
    · simp only [Bool.not_true, mem_compl]
      have h := hCut i
      rw [mem_compl] at h
      tauto
  let f : ↥A ≃ ↥Aᶜ := flip.subtypeEquiv hSide
  refine ⟨f,fun x => ?_⟩
  change M.Adj x.val (flip x.val) ∨ (x.val ∉ M.verts ∧ flip x.val ∉ M.verts)
  generalize x.val = v
  obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective v
  rw [hFlip]
  cases b
  · exact hMatching i
  · exact (hMatching i).elim (fun h => Or.inl (M.adj_symm h)) (fun h => Or.inr h.symm)

end OverfullWork.ChenShan
