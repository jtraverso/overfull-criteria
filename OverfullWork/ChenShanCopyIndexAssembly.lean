module

public import OverfullWork.ChenShanMatchingCopyInjection
public import OverfullWork.ChenShanRecutOriginalCopies

@[expose] public section

namespace OverfullWork.ChenShan

open SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

/-- Form one injection from two injections with disjoint images. -/
def disjoint_copy_sum {L R E : Type*} (f : L ↪ E) (g : R ↪ E)
    (h : Disjoint (Set.range f) (Set.range g)) : L ⊕ R ↪ E where
  toFun := Sum.elim f g
  inj' := by
    rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl (f.injective hxy)
    · exact (Set.disjoint_left.mp h ⟨x,rfl⟩ ⟨y,hxy.symm⟩).elim
    · exact (Set.disjoint_left.mp h ⟨y,rfl⟩ ⟨x,hxy⟩).elim
    · exact congrArg Sum.inr (g.injective hxy)

variable {V : Type*}

theorem cast_copy_edge {M N : MultiGraph V} (h : M = N) (c : Copies M) :
    ((Equiv.cast (congrArg Copies h)) c).1 = c.1 := by
  subst N
  rfl

/-- The copy index of a simple host and its exterior retains their
separate physical identities when both use the same unordered edge. -/
noncomputable def recut_copy_sum (M : MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj] :
    Copies M ⊕ H.edgeSet ↪ Copies (M.addCopies (MultiGraph.ofSimpleGraph H)) where
  toFun
    | .inl c => ⟨c.1,⟨c.2.val,c.2.isLt.trans_le (Nat.le_add_right _ _)⟩⟩
    | .inr e => ⟨e.val,⟨M.mult e.val,by
        change M.mult e.val < M.mult e.val + dite (e.val ∈ H.edgeSet) (fun _ => 1) (fun _ => 0)
        simp [e.property]⟩⟩
  inj' := by
    rintro (c | e) (d | f) h
    · rcases c with ⟨x,i⟩
      rcases d with ⟨y,j⟩
      have he : x = y := congrArg Sigma.fst h
      subst y
      have hi : i.val = j.val := congrArg (fun z => z.2.val) h
      exact congrArg Sum.inl (congrArg (Sigma.mk x) (Fin.ext hi))
    · have he : c.1 = f.val := congrArg Sigma.fst h
      have hi : c.2.val = M.mult f.val := congrArg (fun z => z.2.val) h
      exact ((hi.trans (congrArg M.mult he.symm)).not_lt c.2.isLt).elim
    · have he : e.val = d.1 := congrArg Sigma.fst h
      have hi : M.mult e.val = d.2.val := congrArg (fun z => z.2.val) h
      exact ((hi.symm.trans (congrArg M.mult he)).not_lt d.2.isLt).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg Sigma.fst h))

@[simp] theorem recut_copy_sum_left (M : MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Copies M) : (recut_copy_sum M H (.inl c)).1 = c.1 := rfl

@[simp] theorem recut_copy_sum_right (M : MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (e : H.edgeSet) : (recut_copy_sum M H (.inr e)).1 = e.val := rfl

end OverfullWork.ChenShan
