module

public import OverfullWork.ChenShanOrdinaryRoundDegrees

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- A prefix of the ordinary matching process. Its omitted sets are
stored with the matchings so later requests can depend on the prefix. -/
structure OrdinaryMatchingHistory (G : SimpleGraph V) (s : ℕ) where
  omitted : Fin s → Finset V
  round : Fin s → SimpleGraph V
  host : ∀ i, round i ≤ G
  edges_disjoint : Pairwise fun i j => Disjoint (round i) (round j)
  degree : ∀ i v, ((round i).neighborSet v).ncard = if v ∈ omitted i then 0 else 1

namespace OrdinaryMatchingHistory

variable {G : SimpleGraph V} {s : ℕ}

def used (H : OrdinaryMatchingHistory G s) : SimpleGraph V := ⨆ i, H.round i

omit [Fintype V] in
theorem used_le (H : OrdinaryMatchingHistory G s) : H.used ≤ G := iSup_le H.host

def empty (G : SimpleGraph V) : OrdinaryMatchingHistory G 0 where
  omitted := Fin.elim0
  round := Fin.elim0
  host := fun i => Fin.elim0 i
  edges_disjoint := fun i => Fin.elim0 i
  degree := fun i => Fin.elim0 i

omit [Fintype V] in
theorem empty_used (G : SimpleGraph V) : (empty G).used = ⊥ := by
  ext v w
  simp [used,empty]

def append (H : OrdinaryMatchingHistory G s) (S : Finset V) (P : SimpleGraph V)
    (hP : P ≤ G) (hDis : Disjoint H.used P)
    (hDegree : ∀ v, (P.neighborSet v).ncard = if v ∈ S then 0 else 1) :
    OrdinaryMatchingHistory G (s+1) where
  omitted := Fin.lastCases S H.omitted
  round := Fin.lastCases P H.round
  host := Fin.lastCases (by simpa using hP) (fun i => by simpa using H.host i)
  edges_disjoint := by
    intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j,rfl⟩ | rfl
    · simp only [Fin.lastCases_castSucc]
      exact H.edges_disjoint (fun h => hij (congrArg Fin.castSucc h))
    · simpa only [Fin.lastCases_castSucc,Fin.lastCases_last] using
        hDis.mono_left (le_iSup H.round i)
    · simpa only [Fin.lastCases_castSucc,Fin.lastCases_last] using
        hDis.symm.mono_right (le_iSup H.round j)
    · exact (hij rfl).elim
  degree := by
    intro i v
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩ | rfl
    · simpa only [Fin.lastCases_castSucc] using H.degree i v
    · simpa only [Fin.lastCases_last] using hDegree v

omit [Fintype V] in
theorem append_used (H : OrdinaryMatchingHistory G s) (S : Finset V) (P : SimpleGraph V)
    (hP : P ≤ G) (hDis : Disjoint H.used P)
    (hDegree : ∀ v, (P.neighborSet v).ncard = if v ∈ S then 0 else 1) :
    (H.append S P hP hDis hDegree).used = H.used ⊔ P := by
  ext v w
  simp only [used,iSup_adj,sup_adj]
  constructor
  · rintro ⟨i,hi⟩
    refine Fin.lastCases ?_ (fun j => ?_) i hi
    · intro h
      exact Or.inr (by simpa [append] using h)
    · intro h
      exact Or.inl ⟨j,by simpa [append] using h⟩
  · rintro (⟨i,hi⟩|hp)
    · exact ⟨i.castSucc,by simpa [append] using hi⟩
    · exact ⟨Fin.last s,by simpa [append] using hp⟩

omit [Fintype V] in
theorem append_omitted_count (H : OrdinaryMatchingHistory G s) (S : Finset V) (P : SimpleGraph V)
    (hP : P ≤ G) (hDis : Disjoint H.used P)
    (hDegree : ∀ v, (P.neighborSet v).ncard = if v ∈ S then 0 else 1) (v : V) :
    (univ.filter fun i => v ∈ (H.append S P hP hDis hDegree).omitted i).card =
      (univ.filter fun i => v ∈ H.omitted i).card + if v ∈ S then 1 else 0 := by
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [append,Fin.lastCases_castSucc,Fin.lastCases_last]

end OrdinaryMatchingHistory
end OverfullWork.ChenShan
