module

public import OverfullWork.ChenShanRecutPaletteParts

@[expose] public section

namespace OverfullWork.ChenShan

open Finset UniformSubsetSampling
open scoped Classical

universe u v

/-- Joint sampling on the actual recut. Given the exterior palette data
satisfying the incidence and capacity hypotheses of §5.1.2, the
preferred-edge, capacity, and profile bounds all hold for one labelling. -/
theorem exists_joint_palette_labelling_of_recut
    (β θ δ ζ Corder Ctests Dtests Etests testRate cellRate ε : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) (hδ : 0 < δ) (hζ : 0 < ζ) (hOrder : 0 < Corder)
    (hCtests : 0 ≤ Ctests) (hDtests : 0 ≤ Dtests) (hEtests : 0 ≤ Etests)
    (hRate : 0 ≤ testRate) (hCellRate : 0 < cellRate) (hε : 0 < ε) (hεOne : ε ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ {V : Type u} {I : Type v} {J X G O Q L Z : Type*} [Fintype I] [Fintype J] [Fintype X]
    [Fintype G] [Fintype O] [Fintype Q] [Fintype L]
    {D : L → Type*} [∀ l, Fintype (D l)],
    ∀ (shore E : Bool → Finset V) (base : I → Finset V) (p : I → Bool)
      (profile : X → Finset V) (q c e h : ℕ) (group : Fin q → G),
      0 < q → 2 ≤ Fintype.card J*c →
      Disjoint (shore false) (shore true) →
      Pairwise (fun i j => Disjoint (base i) (base j)) →
      (∀ b, let B := (univ : Finset I).filter (fun i => p i = b)
        B.card = h ∧ Disjoint (E b) (B.biUnion base) ∧
          E b ∪ B.biUnion base = shore b ∧ (E b).card = e) →
      (∀ i, (base i).card = q*Fintype.card J*c) →
      q ∣ e → (e = 0 ∨ 2*q ≤ e) →
      (∀ g, (univ.filter (fun l => group l = g)).Nonempty) →
    let P := RecutPalettePart base E
    let W (i : P) := ↥(recutPart base E i.1)
    let s (b : Fin q ⊕ G) (i : P) := recutPaletteQuota (J := J) group c e b i.1
    let prop := recutPaletteProportion group
    ∀ (k : ℕ), 0 < k → N ≤ k →
    ∀ (a : ℝ), 0 ≤ a → a ≤ η*k →
    ∀ (fraction : Fin q ⊕ G → ℝ),
      δ ≤ 1/(q:ℝ) → (∀ b, 0 < fraction b) →
      (∑ i : P, (Fintype.card (W i):ℝ)) ≤ Corder*k →
      (Fintype.card ((Fin q ⊕ G) × O):ℝ) ≤ Ctests*k →
      (Fintype.card ((Fin q ⊕ G) × Q):ℝ) ≤ Dtests →
      (Fintype.card ((Fin q ⊕ G) × L):ℝ) ≤ Etests →
      (Fintype.card (I × (Fin q × J) × X):ℝ) ≤ testRate*k →
      cellRate*k ≤ (c:ℝ) →
    ∀ (cO : O → ℝ) (AO : O → ∀ i : P, Finset (W i))
      (cQ : Q → ℝ) (wQ : Q → ∀ i : P, W i → ℝ) (cap : Z → ℝ)
      (A : ∀ l, PaletteBlockCapacityInput (Σ i : P, W i) Z (D l)),
      (∀ o, θ*k ≤ cO o) →
      (∀ o, β*cO o/4 ≤ ∑ i, ((AO o i).card:ℝ)) →
      (∀ x, θ*k ≤ cQ x) →
      (∀ x, cQ x/2 ≤ ∑ i, ∑ v, wQ x i v) →
      (∀ x i v, 0 ≤ wQ x i v ∧ wQ x i v ≤ a) →
      (∀ l, ζ*k ≤ (A l).edgeCount) →
      (∀ b l, (A l).Admissible (prop b) (fraction b) a cap) →
    ∃ (seed : (Fin q × Option J) → ∀ i : I ⊕ Bool, Finset (recutPart base E i))
      (π : ∀ i : P, Equiv.Perm (W i))
      (Y : (b : Fin q ⊕ G) → BlockParts (V := W) (s b))
      (labels : Bool → Fin q → Finset V),
      (∀ z i, (seed z i).card = recutSlotSize q c e z i) ∧
      (∀ l i, (Y (.inl l) i).val =
        permutationImage (univ.biUnion (fun j : Option J => seed (l,j) i.1)) (π i)) ∧
      (∀ g i, (Y (.inr g) i).val =
        (univ.filter (fun l => group l = g)).biUnion (fun l => (Y (.inl l) i).val)) ∧
      (∀ b o, β*prop b*cO o/8 ≤ ordinaryBlockPreferred (s b) (AO o) (Y b)) ∧
      (∀ b x, prop b*cQ x/3 ≤ specialBlockPreferred (s b) (wQ x) (Y b)) ∧
      (∀ b l, (13/8:ℝ)*fraction b*(A l).edgeCount ≤
        (A l).statistic (prop b) (fraction b) cap (blockPartsSelected (s b) (Y b))) ∧
      RecutLabelledCore profile shore E base p q c e h ε
        (fun i z => recutPermutedCell seed (extendRecutPermutations π) (z.1,some z.2) (.inl i))
        (fun b l => recutPermutedCell seed (extendRecutPermutations π) (l,none) (.inr b)) labels := by
  obtain ⟨η,hη,Npalette,hPalette⟩ :=
    exists_palette_blocks_with_preferred_edges_capacity_and_tests
      β θ δ ζ Corder Ctests Dtests Etests hβ hθ hδ hζ hOrder hCtests hDtests hEtests
  obtain ⟨Nprofile,hRisk⟩ := exists_recut_palette_profile_threshold testRate cellRate ε
    hRate hCellRate hε hεOne
  refine ⟨η,hη,max Npalette Nprofile,?_⟩
  intro V I J X G O Q L Z _ _ _ _ _ _ _ D _ shore E base p profile q c e h group
    hq hc hShore hDis hPart hBase hDiv hESize hGroup P W s prop
  obtain ⟨hCoarse,hTwo,hFrac⟩ := recut_palette_part_quotas (J := J) base E q c e group hq hc
    hBase (fun b => (hPart b).2.2.2) hDiv hESize hGroup
  obtain ⟨seed,hSeedDis,hSeedCover,hSeedSize⟩ :=
    exists_recut_permutation_seeds (J := J) base E q c e hDiv hBase (fun b => (hPart b).2.2.2)
  obtain ⟨hFineDis,hFineCover,hFineSize⟩ := recut_fine_seed_partition c e seed
    hSeedDis hSeedCover hSeedSize
  have hNonempty (i : I) : (base i).Nonempty := by
    apply card_pos.mp
    rw [hBase, mul_assoc]
    exact Nat.mul_pos hq (by omega : 0 < Fintype.card J*c)
  intro k hk hN a ha haη fraction hδq hf hOrder' hO hQ hL hCount hCell
    cO AO cQ wQ cap A hcO hAO hcQ hwQ hWeights hLarge hAdmissible
  let fine (l : Fin q) (i : P) : Finset (W i) := univ.biUnion (fun j : Option J => seed (l,j) i.1)
  let extra (π : ∀ i : P, Equiv.Perm (W i)) :=
    recutProfileFailure seed profile ε (extendRecutPermutations π)
  have hExtra := hRisk seed profile k c e ((le_max_right _ _).trans hN) hCount hCell hNonempty hSeedSize
  obtain ⟨π,Y,hProfile,hImage,hOrd,hSpecial,hCapacity,_,_,hUnion⟩ :=
    hPalette (V := W) k hk ((le_max_left _ _).trans hN) a ha haη group s prop fraction
      hCoarse hTwo hFrac
      (fun b => hδq.trans (recut_palette_proportion_bounds group hq hGroup b).1)
      (fun b => (recut_palette_proportion_bounds group hq hGroup b).2) hf hOrder' hO hQ hL cO AO cQ wQ cap A
      hcO hAO hcQ hwQ hWeights hLarge hAdmissible fine
      (fun i => hFineDis i.1)
      (fun i => by
        ext x
        simpa only [fine,mem_biUnion] using (Finset.ext_iff.mp (hFineCover i.1) x))
      (fun l i => hFineSize l i.1)
      extra (blockMean_le_of_fintype hExtra)
  obtain ⟨labels,hLabels⟩ := recut_labels_of_part_permutations profile shore E base p q c e h ε
    seed (extendRecutPermutations π) hShore hDis hPart hSeedDis hSeedCover hSeedSize hε.le hBase hProfile
  refine ⟨seed,π,Y,labels,hSeedSize,hImage,?_,hOrd,hSpecial,hCapacity,hLabels⟩
  intro g i
  ext x
  simpa only [mem_biUnion] using (Finset.ext_iff.mp (hUnion g i) x)

end OverfullWork.ChenShan
