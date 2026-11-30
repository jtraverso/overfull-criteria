module

public import OverfullWork.ChenShanInsertionBatch
public import OverfullWork.ChenShanTransferBatchAssembly
public import OverfullWork.ChenShanJointTransferBounds
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion
open scoped Classical

/-- Insert every labelled batch on its own side and interval. The
resulting cells give the exact surplus and the rounded destination
tests for routing. Forward copies of the chosen boundary stay in
their original base cluster. -/
theorem exists_labelled_insertions_on_expanded_cycle
    {V I W L J T : Type*} {S : Bool → Type*}
    [Fintype V] [Fintype I] [Fintype W] [Fintype J] [Fintype T] [∀ b, Fintype (S b)]
    (G : SimpleGraph V) (base : (Σ b : Bool, S b) ≃ I)
    (s : I ≃ I) (r : W ≃ W) (start : I)
    (labels : L → Finset V)
    (O : L → Copy W I × (J × T) → Finset V)
    (mark : Copy W I → J) (m u : L → ℕ) (cap : L → T → ℕ)
    (hOldSize : ∀ l p, (O l p).card = m l)
    (hOldDis : ∀ l, Pairwise (fun p q => Disjoint (O l p) (O l q)))
    (extra : L → T → W × Bool → Finset V)
    (initialBase : I → Finset V) (vertexSide : V → Bool)
    (avoid : ∀ b, S b)
    (θ δ μ d γ : ℝ) (hθ : 0 ≤ θ)
    (hd : 0 ≤ d) (hHalf : d ≤ μ/4)
    (hγ : 0 ≤ γ) (hγOne : γ ≤ 1) (hγSmall : γ ≤ μ/8)
    (hRound : ∀ l, 1 ≤ (μ/4)*(m l:ℝ))
    (hEdit : ∀ l t, ((Fintype.card J+2:ℕ):ℝ)*u l+2*cap l t ≤ γ*((m l:ℝ)+u l))
    (opp : ∀ b, S b → Finset V) (n : ℕ) (hn : 0 < n)
    (hOppDis : ∀ b, Pairwise (fun i j => Disjoint (opp b i) (opp b j)))
    (hOppSize : ∀ b i, (opp b i).card = n)
    (hg : ∀ b, 2 ≤ (δ-θ)*(Fintype.card (S b):ℝ))
    (hTotal : ∀ l t a x, x ∈ extra l t a → δ*(Fintype.card (S a.2):ℝ)*n ≤
      profileCount (univ.biUnion (opp a.2)) (outProfile (retainedDigraph G) x))
    (hLower : ∀ side (i : S side) x,
      θ*n ≤ profileCount (opp side i) (outProfile (retainedDigraph G) x) →
      ∀ l b q, b.2.1 = s (base ⟨side,i⟩) →
        μ*(O l (b,q)).card ≤ profileCount (O l (b,q)) (outProfile (retainedDigraph G) x))
    (hExtraSize : ∀ l t a, (extra l t a).card = 3*Fintype.card (S a.2)*(Fintype.card J*u l)) :
    let index := transferBatchesEquiv (W := W) base
    let initial l a t := univ.biUnion (fun j => O l (a,(j,t)))
    let pool l (p : T × (W × Bool)) :=
      univ.biUnion (fun i : S p.2.2 × Fin 3 => initial l (index ⟨p.2,i⟩) p.1) ∪ extra l p.1 p.2
    let loss (l : L) (p : Copy W I × (J × T)) :=
      cap l p.2.2 + if p.2.1 = mark p.1 then Fintype.card J*u l+cap l p.2.2 else 0
    (∀ l t a (i : S a.2 × Fin 3), Disjoint (initial l (index ⟨a,i⟩) t) (extra l t a)) →
    (∀ l, Pairwise (fun p q => Disjoint (pool l p) (pool l q))) →
    (∀ l, univ.biUnion (pool l) = labels l) →
    (∀ l t a x, x ∈ pool l (t,a) → vertexSide x = a.2) →
    (∀ l w t, initial l (w,start,.forward) t ⊆ initialBase start) →
    ∃ (B : L → Copy W I × T → Finset V)
      (added : L → T → ∀ a : W × Bool, S a.2 → ℕ),
      (∀ l, univ.biUnion (B l) = labels l) ∧
      (∀ l, Pairwise (fun p q => Disjoint (B l p) (B l q))) ∧
      (∀ l a t, initial l a t ⊆ B l (a,t)) ∧
      (∀ l t a i k, (B l (index ⟨a,(i,k)⟩,t)).card =
        Fintype.card J*m l+(if k = 0 then added l t a i else 0)) ∧
      (∀ l t a, (∑ i, added l t a i) = 3*Fintype.card (S a.2)*(Fintype.card J*u l)) ∧
      (∀ l t a i, added l t a i ≤ ⌈4*((extra l t a).card:ℝ)/((δ-θ)*(Fintype.card (S a.2):ℝ))⌉₊+1) ∧
      (∀ l t a i x, x ∈ B l (index ⟨a,i⟩,t) → vertexSide x = a.2) ∧
      (∀ l w t, B l ((w,start,.forward),t) ⊆ initialBase start) ∧
      (∀ l t a k, B l (index ⟨a,(avoid a.2,k)⟩,t) = initial l (index ⟨a,(avoid a.2,k)⟩) t) ∧
      ∀ l a t x, x ∈ B l (a,t) \ initial l a t →
        ∀ b q, required s r start a b → ∀ j,
          ⌈d*(m j+u j)+loss j (b,q)⌉₊ ≤ ((O j (b,q)).filter (G.Adj x)).card := by
  intro index initial pool loss hExtra hPoolDis hPoolCover hSide hBoundary
  let sides (b : Bool) : S b ↪ I :=
    ⟨fun i => base ⟨b,i⟩,fun _ _ h => (Sigma.mk.inj_iff.mp (base.injective h)).2.eq⟩
  have hCosts (l : L) (b : Copy W I) (q : J × T) :
      m l+u l ≤ 2*(O l (b,q)).card ∧ (loss l (b,q):ℝ)+1 ≤ (μ/2)*(O l (b,q)).card := by
    obtain ⟨_,hGrow,hRound'⟩ := marked_capacity_and_rounded_margin_of_edit_budget
      (m l) (u l) (cap l q.2) (Fintype.card J) γ μ hγ hγOne hγSmall (hRound l) (hEdit l q.2)
    have hLoss : loss l (b,q) ≤ Fintype.card J*u l+2*cap l q.2 := by
      dsimp [loss]
      split_ifs <;> omega
    rw [hOldSize]
    exact ⟨hGrow,(add_le_add_left (by exact_mod_cast hLoss :
      (loss l (b,q):ℝ) ≤ ↑(Fintype.card J*u l+2*cap l q.2)) 1).trans hRound'⟩
  have hLocal (l : L) (t : T) (a : W × Bool) := by
    let old (i : S a.2 × Fin 3) := initial l (index ⟨a,i⟩) t
    have hD : Pairwise (fun i j => Disjoint (old i) (old j)) := by
      intro i j hij
      apply disjoint_biUnion_left _ _ _ |>.mpr
      intro v _
      apply disjoint_biUnion_right _ _ _ |>.mpr
      intro z _
      exact hOldDis l (fun h => hij ((Sigma.mk.inj_iff.mp
        (index.injective (congrArg Prod.fst h))).2.eq))
    have hCard (i) : (old i).card = Fintype.card J*m l := by
      change (univ.biUnion (fun j => O l (index ⟨a,i⟩,(j,t)))).card = _
      rw [card_biUnion (fun j _ k _ h => hOldDis l
        (fun e => h (congrArg (fun p : Copy W I × (J × T) => p.2.1) e)))]
      simp [hOldSize]
    exact exists_tested_insertion_batch G s r start a.1 (sides a.2) old hD
      (Fintype.card J*m l) hCard (extra l t a) (hExtra l t a) (opp a.2) (hOppDis a.2)
      n hn (hOppSize a.2) (avoid a.2) θ δ hθ (hg a.2) (hTotal l t a)
      O (fun j => m j+u j) loss d μ hd hHalf (hLower a.2) hCosts
  choose C added hCD hCov hSub hCard hSum hCap hFixed hTest using hLocal
  let B (l : L) (p : Copy W I × T) :=
    let i := index.symm p.1
    C l p.2 i.1 i.2
  have hCell (l t a i) : B l (index ⟨a,i⟩,t) = C l t a i :=
    congrArg (fun p : Σ a : W × Bool, S a.2 × Fin 3 => C l t p.1 p.2)
      (index.symm_apply_apply ⟨a,i⟩)
  have hMem (l t a i) : C l t a i ⊆ pool l (t,a) :=
    (subset_biUnion_of_mem _ (mem_univ i)).trans_eq (hCov l t a)
  refine ⟨B,added,?_,?_,?_,?_,fun l t a => (hSum l t a).trans (hExtraSize l t a),
    hCap,?_,?_,?_,?_⟩
  · intro l
    rw [← hPoolCover l]
    ext x
    constructor
    · intro hx
      obtain ⟨⟨k,t⟩,_,hk⟩ := mem_biUnion.mp hx
      obtain ⟨⟨a,i⟩,rfl⟩ := index.surjective k
      rw [hCell] at hk
      exact mem_biUnion.mpr ⟨(t,a),mem_univ _,hMem l t a i hk⟩
    · intro hx
      obtain ⟨⟨t,a⟩,_,ha⟩ := mem_biUnion.mp hx
      change x ∈ (univ.biUnion (fun i : S a.2 × Fin 3 => initial l (index ⟨a,i⟩) t)) ∪
        extra l t a at ha
      rw [← hCov l t a] at ha
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨(index ⟨a,i⟩,t),mem_univ _,by rwa [hCell]⟩
  · rintro l ⟨k,t⟩ ⟨k',t'⟩ hne
    obtain ⟨⟨a,i⟩,rfl⟩ := index.surjective k
    obtain ⟨⟨b,j⟩,rfl⟩ := index.surjective k'
    rw [hCell,hCell]
    by_cases h : (t,a) = (t',b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact hCD l t a (fun e => hne (by rw [e]))
    · exact (hPoolDis l h).mono (hMem l t a i) (hMem l t' b j)
  · intro l k t
    obtain ⟨⟨a,i⟩,rfl⟩ := index.surjective k
    rw [hCell]
    exact hSub l t a i
  · intro l t a i k
    rw [hCell]
    exact hCard l t a i k
  · intro l t a i x hx
    rw [hCell] at hx
    exact hSide l t a x (hMem l t a i hx)
  · intro l w t
    obtain ⟨⟨a,i⟩,he⟩ := index.surjective (w,start,.forward)
    have hSlot : i.2 ≠ 0 := by
      intro hz
      have hv := congrArg (fun k : Copy W I => k.2.2) he
      change ofTransferIndex i.2 = .forward at hv
      simp [hz,ofTransferIndex] at hv
    rw [← he,hCell,hFixed l t a i (Or.inr hSlot)]
    change initial l (index ⟨a,i⟩) t ⊆ initialBase start
    rw [he]
    exact hBoundary l w t
  · intro l t a k
    rw [hCell]
    exact hFixed l t a (avoid a.2,k) (Or.inl rfl)
  · intro l k t x hx b q hr j
    obtain ⟨⟨a,i⟩,rfl⟩ := index.surjective k
    rw [hCell] at hx
    simpa only [Nat.cast_add] using hTest l t a i x hx b q hr j

end OverfullWork.ChenShan.ExpandedCycleVisit
