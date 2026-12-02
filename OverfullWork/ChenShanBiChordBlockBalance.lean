module

public import OverfullWork.ChenShanWalkOccurrenceMatchings
public import OverfullWork.KuhnOsthusAugmentedChordBalance
public import OverfullWork.KuhnOsthusChordMatchingLoads

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion BiUniversalWalkPadding DirectedDemandHall
open scoped Classical

/-- Label the physical occurrences by their elementary chord sequence.
Padding can take any label from its own part: it contributes the same
amount at a cluster and at that cluster's successor. -/
theorem BiWalkOccurrenceLayout.exists_balanced_block_labels
    {I : Type*} [Fintype I] {len d : ℕ} {s : Equiv.Perm I}
    {parent : Fin len → I} {colour : Fin len → Bool}
    (W : BiWalkOccurrenceLayout s parent colour d)
    (anchor : Bool → I) (hAnchor : ∀ b, W.shore (anchor b) = b) :
    ∃ owner : Fin len → I,
      (∀ j, owner (W.chords j) = j.1) ∧ (∀ i, W.shore (owner i) = colour i) ∧
      ∀ j x,
        (∑ i : Fin len, if owner i = j ∧ parent i = x then (1:ℕ) else 0) +
          (if s (s j) = s x then 1 else 0) =
        (∑ i : Fin len, if owner i = j ∧ parent (finRotate len i) = s x then (1:ℕ) else 0) +
          (if j = s x then 1 else 0) := by
  classical
  let owner (i : Fin len) :=
    if h : ∃ a, W.chords a = i then h.choose.1 else anchor (colour i)
  have hOwner (a : ChordPositions W.tail) : owner (W.chords a) = a.1 := by
    have h : ∃ a', W.chords a' = W.chords a := ⟨a,rfl⟩
    exact (dite_eq_left h).trans (congrArg Sigma.fst (W.chords.injective h.choose_spec))
  have hPart (i : Fin len) : W.shore (owner i) = colour i := by
    by_cases h : ∃ a, W.chords a = i
    · obtain ⟨a, rfl⟩ := h
      rw [hOwner,(W.chord_ends a).2.2]
    · simp only [owner,dite_eq_right h,hAnchor]
  let A := (univ : Finset (ChordPositions W.tail)).map W.chords
  have hCount (f : Fin len → I) (g : ChordPositions W.tail → I)
      (hf : ∀ a, f (W.chords a) = g a) (j x : I) :
      (∑ i ∈ A, if owner i = j ∧ f i = x then (1:ℕ) else 0) =
        ∑ k : Fin (W.tail j).length, if g ⟨j,k⟩ = x then 1 else 0 := by
    dsimp only [A]
    rw [sum_map,Fintype.sum_sigma]
    simp only [hOwner,hf]
    have he (a : I) :
        (∑ k : Fin (W.tail a).length, if a = j ∧ g ⟨a,k⟩ = x then (1:ℕ) else 0) =
          if a = j then ∑ k : Fin (W.tail j).length, if g ⟨j,k⟩ = x then 1 else 0 else 0 := by
      by_cases h : a = j
      · subst a
        simp
      · simp [h]
    change (∑ a, ∑ k : Fin (W.tail a).length, if a = j ∧ g ⟨a,k⟩ = x then (1:ℕ) else 0) = _
    simp only [he,sum_ite_eq',mem_univ,ite_true]
  refine ⟨owner,hOwner,hPart,fun j x => ?_⟩
  have hLeft :
      (∑ i ∈ A, if owner i = j ∧ parent i = x then (1:ℕ) else 0) =
        (chordSources s j (W.tail j)).count x := by
    rw [hCount parent (chordSource s W.tail) (fun a => (W.chord_ends a).1),
      ← sum_positions_eq_count]
    apply Fintype.sum_equiv (finCongr (chordSources_length s j (W.tail j)).symm)
    intro k
    simp only [chordSource,chordSources,List.getElem_map,List.getElem_dropLast]
    rfl
  have hRight :
      (∑ i ∈ A, if owner i = j ∧ parent (finRotate len i) = s x then (1:ℕ) else 0) =
        (W.tail j).count (s x) := by
    rw [hCount (fun i => parent (finRotate len i)) (chordTarget W.tail)
      (fun a => (W.chord_ends a).2.1)]
    exact sum_positions_eq_count (W.tail j) (s x)
  have hPadding :
      (∑ i ∈ Aᶜ, if owner i = j ∧ parent i = x then (1:ℕ) else 0) =
      (∑ i ∈ Aᶜ, if owner i = j ∧ parent (finRotate len i) = s x then (1:ℕ) else 0) := by
    apply sum_congr rfl
    intro i hi
    have h : ¬ ∃ a, W.chords a = i := by simpa [A] using hi
    rw [W.other_arcs i h,s.injective.eq_iff]
  have hOut := sum_add_sum_compl A (fun i => if owner i = j ∧ parent i = x then (1:ℕ) else 0)
  have hIn := sum_add_sum_compl A
    (fun i => if owner i = j ∧ parent (finRotate len i) = s x then (1:ℕ) else 0)
  rw [hLeft,hPadding] at hOut
  rw [hRight] at hIn
  have hBalance := chord_count_balance s j (s (s j)) x (W.tail j) (W.route_end j)
  omega

/-- Route each requested edge from its target to the successor of its
source, using two-step blocks of the corresponding shore. A separate
padding load on each shore preserves the local balance. -/
theorem locally_balanced_two_step_loads
    {I J : Type*} [Fintype I] [Fintype J] {len : ℕ} (s : Equiv.Perm I)
    (shore : I → Bool) (hShore : ∀ x, shore (s x) = !shore x)
    (owner parent : Fin len → I)
    (hBlock : ∀ j x,
      (∑ i : Fin len, if owner i = j ∧ parent i = x then (1:ℕ) else 0) +
        (if s (s j) = s x then 1 else 0) =
      (∑ i : Fin len, if owner i = j ∧ parent (finRotate len i) = s x then (1:ℕ) else 0) +
        (if j = s x then 1 else 0))
    (src dst : J → I) (steps : J → ℕ) (pad : Bool → ℕ)
    (hEnd : ∀ j, ((s : I → I)^[2])^[steps j] (dst j) = s (src j)) :
    let load x := (∑ j, ∑ p ∈ range (steps j),
      if ((s : I → I)^[2])^[p] (dst j) = x then (1:ℕ) else 0) + pad (shore x)
    ∀ x,
      (∑ i : Fin len, if parent i = x then load (owner i) else 0) +
        (∑ j, if src j = x then (1:ℕ) else 0) =
      (∑ i : Fin len, if parent (finRotate len i) = s x then load (owner i) else 0) +
        (∑ j, if dst j = s x then (1:ℕ) else 0) := by
  classical
  intro load x
  let t := s.trans s
  have ht (i : I) : t i = s (s i) := rfl
  have htFun : (t : I → I) = (s : I → I)^[2] := by
    funext i
    simp [ht,Function.iterate_succ_apply']
  have hPad : shore (s.symm x) = shore (s x) := by
    have h := hShore (s.symm x)
    rw [s.apply_symm_apply] at h
    rw [hShore, h, Bool.not_not]
  have hFlow :
      load (s x) + (∑ j, if src j = x then (1:ℕ) else 0) =
        load (s.symm x) + (∑ j, if dst j = s x then (1:ℕ) else 0) := by
    have h := sum_congr (s₁ := (univ : Finset J)) rfl
      (fun j _ => forward_load_telescope t (dst j) (s.symm x) (steps j))
    simp only [sum_add_distrib,ht,htFun,s.apply_symm_apply,hEnd,s.injective.eq_iff] at h
    dsimp only [load]
    rw [hPad]
    omega
  have hGroup (f : Fin len → I) (y : I) :
      (∑ j, load j * ∑ i, if owner i = j ∧ f i = y then (1:ℕ) else 0) =
        ∑ i, if f i = y then load (owner i) else 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases hi : f i = y <;> simp [hi,eq_comm (a := owner i)]
  have hBalance := sum_congr (s₁ := (univ : Finset I)) rfl
    (fun j _ => congrArg (load j * ·) (hBlock j x))
  simp only [s.injective.eq_iff,← s.eq_symm_apply,mul_add,sum_add_distrib,
    mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at hBalance
  rw [hGroup parent x,hGroup (fun i => parent (finRotate len i)) (s x)] at hBalance
  omega

private theorem same_cycle_square_of_shore_eq {I : Type*} [Fintype I] (s : Equiv.Perm I)
    (shore : I → Bool) (hShore : ∀ x, shore (s x) = !shore x) {x y : I}
    (hCycle : s.SameCycle x y) (hSame : shore x = shore y) :
    (s^2).SameCycle x y := by
  obtain ⟨n,hn⟩ := hCycle.exists_nat_pow_eq
  have evenStep (k : ℕ) : shore ((s^(2*k)) x) = shore x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega,pow_succ',pow_succ',Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply,hShore,hShore,Bool.not_not,ih]
  have hnEven : n = 2*(n/2) := by
    by_contra! h
    have he : n = 2*(n/2)+1 := by omega
    have hy : shore y = !shore x := by
      rw [← hn,he,pow_succ',Equiv.Perm.mul_apply,hShore,evenStep]
    cases hx : shore x <;> simp_all
  have he : ((s^2)^(n/2)) x = y := by
    rw [← pow_mul,← hnEven,hn]
  exact he ▸ (Equiv.Perm.SameCycle.refl (s^2) x).pow_right

/-- The requests for one bipartite factor have short two-step routes.
The total number of uses of an elementary block is constant on each
shore before any padding is added. -/
theorem exists_balanced_two_step_routes {I J : Type*} [Fintype I] [Fintype J]
    (s : Equiv.Perm I) (shore : I → Bool) (hShore : ∀ x, shore (s x) = !shore x)
    (hCycle : ∀ x y, s.SameCycle x y) (src dst : J → I)
    (hCross : ∀ j, shore (dst j) = !shore (src j))
    (hBalance : ∀ x,
      (∑ j, if dst j = x then (1:ℕ) else 0) = ∑ j, if s (src j) = x then (1:ℕ) else 0) :
    ∃ steps : J → ℕ,
      let load (j : J) (x : I) :=
        ∑ p ∈ range (steps j), if ((s : I → I)^[2])^[p] (dst j) = x then (1:ℕ) else 0
      (∀ j, ((s : I → I)^[2])^[steps j] (dst j) = s (src j)) ∧
      (∀ j x, load j x ≤ 1) ∧
      ∀ x y, shore x = shore y → (∑ j, load j x) = ∑ j, load j y := by
  classical
  have hSquare {x y} (h : shore x = shore y) : (s^2).SameCycle x y :=
    same_cycle_square_of_shore_eq s shore hShore (hCycle x y) h
  obtain ⟨steps,hEnd,hSmall,hTotal⟩ := exists_balanced_forward_chord_loads_on_cycles (s^2)
    dst (fun j => s (src j)) (fun j => hSquare ((hCross j).trans (hShore (src j)).symm))
    hBalance
  simp only [Equiv.Perm.coe_pow] at hEnd hSmall hTotal
  exact ⟨steps,fun j => (hEnd j).2,hSmall,fun x y h => hTotal x y (hSquare h)⟩

/-- The bipartite matching loads for one ordinary factor. The two
shore constants can differ, so the rounding is performed on each
shore. Every physical row pair meets the same exact total. -/
theorem BiWalkOccurrenceLayout.exists_balanced_matching_loads
    {I V : Type*} [Fintype I] [Nonempty I] [Fintype V] {len d q scale target : ℕ}
    {s : Equiv.Perm I} {parent : Fin len → I} {colour : Fin len → Bool}
    (W : BiWalkOccurrenceLayout s parent colour d) (σ : Equiv.Perm V) (cluster : V → I)
    (H : Fin q → Digraph V) (tag : V → Fin q)
    (hCycle : ∀ x y, s.SameCycle x y)
    (hCross : ∀ v, W.shore (cluster (σ v)) = !W.shore (cluster v))
    (hCluster : ∀ i, ((univ : Finset V).filter (fun x => cluster x = i)).card =
      ((univ : Finset V).filter (fun x => cluster x = s i)).card)
    (hArc : ∀ i x y, (H i).Adj x y ↔ tag x = i ∧ σ x = y)
    (hSize : ∀ i, Fintype.card (Arc (H i)) ≤ scale/2)
    (hScale : 24 ≤ scale) (hLo : q*(12*scale) ≤ target) (hHi : target ≤ q*(12*(scale+1))) :
    HasBalancedChordLoads H cluster s parent scale target := by
  classical
  let root := Classical.choice (inferInstance : Nonempty I)
  let anchor (b : Bool) := if W.shore root = b then root else s root
  have hAnchor (b : Bool) : W.shore (anchor b) = b := by
    by_cases h : W.shore root = b
    · simpa only [anchor,ite_eq_left h] using h
    · simp only [anchor,ite_eq_right h,W.successor_alternates]
      cases hb : W.shore root <;> cases b <;> simp_all
  obtain ⟨owner,_,hPart,hBlock⟩ := W.exists_balanced_block_labels anchor hAnchor
  obtain ⟨steps,hEnd,hSmall,hTotal⟩ := exists_balanced_two_step_routes s W.shore
    W.successor_alternates hCycle cluster (cluster ∘ σ) hCross
    (balanced_requests_of_factor cluster s σ hCluster)
  let R (i : Fin q) := (univ : Finset V).filter (fun v => tag v = i)
  let use (v : V) (x : I) :=
    ∑ p ∈ range (steps v), if ((s : I → I)^[2])^[p] (cluster (σ v)) = x then (1:ℕ) else 0
  let count (i : Fin q) (x : I) := ∑ v ∈ R i, use v x
  let e (i : Fin q) : R i ≃ Arc (H i) :=
    ⟨fun v => ⟨(v.val,σ v.val),(hArc _ _ _).mpr ⟨(mem_filter.mp v.prop).2,rfl⟩⟩,
      fun z => ⟨z.val.1,mem_filter.mpr ⟨mem_univ _,((hArc _ _ _).mp z.prop).1⟩⟩,
      fun _ => rfl,fun z => Subtype.ext (Prod.ext rfl ((hArc _ _ _).mp z.prop).2)⟩
  have hBound (i : Fin q) (x : I) : count i x ≤ scale/2 := by
    have h := sum_le_sum (s := R i) (fun v _ => hSmall v x)
    calc
      count i x ≤ (R i).card := by simpa only [count,use,Function.comp_apply,sum_const,Nat.nsmul_eq_mul,mul_one] using h
      _ = Fintype.card (Arc (H i)) := (Fintype.card_coe _).symm.trans (Fintype.card_congr (e i))
      _ ≤ _ := hSize i
  let total (b : Bool) := ∑ v, use v (anchor b)
  have hCount (x : I) : (∑ i, count i x) = total (W.shore x) := by
    simp only [count,R,sum_filter]
    rw [sum_comm]
    simpa only [use,total,Function.comp_apply,sum_ite_eq,mem_univ,ite_true] using
      hTotal x (anchor (W.shore x)) (hAnchor _).symm
  have hCap (b : Bool) : total b ≤ q*(scale/2) := by
    rw [← hAnchor b,← hCount]
    simpa only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using
      (sum_le_sum (s := (univ : Finset (Fin q))) (fun i _ => hBound i (anchor b)))
  have hPadding (b : Bool) :
      ∃ pad : Fin q → ℕ,
        (∀ i (x : {x : I // W.shore x = b}),
          11*scale ≤ count i x+pad i ∧ count i x+pad i ≤ 13*scale) ∧
        ∀ (x : {x : I // W.shore x = b}), (∑ i, (count i x+pad i)) = target := by
    exact exists_rounded_chord_padding q scale (total b) target
      (fun i (x : {x : I // W.shore x = b}) => count i x) hScale
      (fun i x => hBound i x) (fun x => (hCount x).trans (congrArg total x.prop))
      (hCap b) hLo hHi
  choose pad hPad hExact using hPadding
  refine ⟨fun i a => count i (owner a)+pad (colour a) i,?_,?_,?_⟩
  · intro i a
    exact hPad (colour a) i ⟨owner a,hPart a⟩
  · intro a
    exact hExact (colour a) ⟨owner a,hPart a⟩
  · intro i x
    have h := locally_balanced_two_step_loads s W.shore W.successor_alternates owner parent hBlock
      (fun v : R i => cluster v.val) (fun v : R i => cluster (σ v.val))
      (fun v : R i => steps v.val) (fun b => pad b i) (fun v => hEnd v.val) x
    have hOut :
        (∑ z : Arc (H i), if cluster z.val.1 = x then (1:ℕ) else 0) =
        ∑ v : R i, if cluster v.val = x then (1:ℕ) else 0 :=
      (Equiv.sum_comp (e i) (fun z : Arc (H i) => if cluster z.val.1 = x then (1:ℕ) else 0)).symm
    have hIn :
        (∑ z : Arc (H i), if cluster z.val.2 = s x then (1:ℕ) else 0) =
        ∑ v : R i, if cluster (σ v.val) = s x then (1:ℕ) else 0 :=
      (Equiv.sum_comp (e i) (fun z : Arc (H i) => if cluster z.val.2 = s x then (1:ℕ) else 0)).symm
    have he (y : I) : (∑ v : R i, use v.val y) = count i y := sum_coe_sort (R i) (fun v => use v y)
    change ((∑ a, if parent a = x then (∑ v : R i, use v.val (owner a)) +
      pad (W.shore (owner a)) i else 0) + ∑ v : R i, if cluster v.val = x then (1:ℕ) else 0) =
      ((∑ a, if parent (finRotate len a) = s x then (∑ v : R i, use v.val (owner a)) +
      pad (W.shore (owner a)) i else 0) + ∑ v : R i, if cluster (σ v.val) = s x then (1:ℕ) else 0) at h
    rw [hOut,hIn]
    simpa only [he,hPart] using h

/-- Discharge the load input of the common chord preparation for
any factor taken from the bipartite ordinary residue. -/
theorem BiWalkOccurrenceLayout.loads_of_ordered_residue
    {I V : Type*} [Fintype I] [Nonempty I] [Fintype V]
    {len d q g count cap scale target : ℕ} [NeZero g]
    {s : Equiv.Perm I} {parent : Fin len → I} {colour : Fin len → Bool}
    (W : BiWalkOccurrenceLayout s parent colour d) (cluster : V → I)
    (H : Digraph V) (coarse : V → Fin g)
    (root : I) (hCycle : ∀ x, s.SameCycle root x)
    (hCross : ∀ x y, H.Adj x y → W.shore (cluster y) = !W.shore (cluster x))
    (hCluster : ∀ x, (finiteSatisfying (fun v => cluster v = x)).card =
      (finiteSatisfying (fun v => cluster v = s x)).card)
    (hCap : 3*cap ≤ scale) (hScale : 24 ≤ scale)
    (hLo : q*(12*scale) ≤ target) (hHi : target ≤ q*(12*(scale+1)))
    (F : Digraph V) (σ : Equiv.Perm V) (hF : F ≤ H) (hσ : ∀ x y, F.Adj x y ↔ σ x = y)
    (P : OrderedResidueMatchings F coarse q count cap 10) :
    HasBalancedChordLoads P.matching cluster s parent scale target := by
  classical
  obtain ⟨tag,hTag⟩ := P.exists_source_labels σ hσ
  have hFilter (x : I) :
      ((univ : Finset V).filter (fun v => cluster v = x)) = finiteSatisfying (fun v => cluster v = x) := by
    ext v
    simp
  exact W.exists_balanced_matching_loads σ cluster P.matching tag
    (fun x y => (hCycle x).symm.trans (hCycle y))
    (fun v => hCross v (σ v) (hF ((hσ _ _).mpr rfl)))
    (fun x => by rw [hFilter,hFilter]; exact hCluster x) hTag
    (fun i => (P.small i).trans (by omega)) hScale hLo hHi

end OverfullWork.ChenShan.ExpandedCycleVisit
