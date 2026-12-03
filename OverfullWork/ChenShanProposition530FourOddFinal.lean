module

public import OverfullWork.ChenShanProposition530DominantCentral

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u l

noncomputable local instance (priority := high) fourOddFinalCopyDecEq {V : Type u} (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 1200000 in
/-- Case 3 of Proposition 5.30 with uniform thresholds after applying
Lemma 5.29 to the four odd parts. -/
theorem chen_shan_proposition530_four_odd (β ν τ : ℝ)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ β/8) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]
        (P : QuotientParts V Q) (g : SimpleGraph V) (h a : ℕ),
      let G := MultiGraph.ofSimpleGraph g
      let n := Fintype.card V
      let S (q : Q) := P.shore {q}
      N ≤ n → β*n ≤ (h : ℝ) → (a : ℝ) ≤ δ*n →
      G.IsRegularOfDegree h → Fintype.card Q = 4 → (∀ q, Odd (S q).card) →
      HasLemma529Partition g P.part h →
      (∀ q, β*n ≤ (S q).card) →
      (∀ q (v : ↥(S q)), h-a ≤ (G.supportGraph.induce (S q : Set V)).degree v) →
      (∀ q, ExpandsInside (G.supportGraph.induce (S q : Set V)) ν τ univ) →
      ∃ C : G.EdgeColoring h, C.IsFactorization := by
  let σ := β/640
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨εP,ν',NP,hεP,hν',hPack⟩ :=
    exists_lemma530_four_odd_completed_palette.{u,l} β (β/4) ν τ σ hβ hβOne
      (by positivity) hν hντ hτ hσ
  let μ := min ν' σ
  have hμ : 0 < μ := lt_min hν' hσ
  let γ := β/40
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hσB : σ ≤ min (γ/2) (1/2) / 8 := by
    dsimp [γ,σ]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),le_min_iff]
    constructor <;> linarith only [hβOne]
  obtain ⟨εB,NB,hεB,hBalFac⟩ := lemma530_four_odd_balanced_factorization.{u,l}
    γ μ σ hγ hμ (min_le_right _ _) hσB
  let α := β/8
  let σ₂ := β/64
  have hα : 0 < α := by dsimp [α]; positivity
  have hαOne : α ≤ 1 := by dsimp [α]; linarith
  have hσ₂ : 0 < σ₂ := by dsimp [σ₂]; positivity
  have hσα : σ ≤ α/8 := by dsimp [σ,α]; linarith only [hβ]
  have hσ₂α : σ₂ ≤ α/8 := by dsimp [σ₂,α]; linarith
  obtain ⟨εD,ν'',ND,hεD,hν'',hDominantPack⟩ := exists_lemma530_dominant_completed_palette.{u,l}
    α α μ σ σ₂ hα hαOne hα hμ (min_le_right _ _) hσα hσ₂
  let μ₂ := min ν'' σ₂
  have hμ₂ : 0 < μ₂ := lt_min hν'' hσ₂
  obtain ⟨εF,NF,hεF,hDomFac⟩ := lemma530_dominant_residual_factorization.{u,l}
    α μ₂ σ₂ hα hαOne hμ₂ (min_le_right _ _) hσ₂α
  let ε := min εB (min εD εF)
  have hε : 0 < ε := lt_min hεB (lt_min hεD hεF)
  let N₀ := max NB (max ND NF)
  let δ := min (β/3200) (min (εP * β^2 / 3200) (ε*β/2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let B := max 100 (max (NP : ℝ) N₀)
  let T := max B (max (48/εP) (8/ε))
  obtain ⟨N,hN⟩ := exists_nat_gt (max (T/β) (1/(μ₂*β)^2))
  refine ⟨δ,N,hδ,?_⟩
  intro V Q _ _ P g h a G n S hn hd ha hReg hOrder hOdd hPartition hParts hMin hExpand
  have hSimple (e : Sym2 V) : G.mult e ≤ 1 := by
    change (if e ∈ g.edgeSet then 1 else 0) ≤ 1
    split <;> omega
  have hN' : max (T/β) (1/(μ₂*β)^2) < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hT : T < β*n := by
    have hT' := (le_max_left (T/β) (1/(μ₂*β)^2)).trans_lt hN'
    linarith [(div_lt_iff₀ hβ).mp hT']
  have hB : B < β*n := (le_max_left _ _).trans_lt hT
  have h100 : 100 < β*(n : ℝ) := (le_max_left _ _).trans_lt hB
  have hnPos : 0 < n := by
    by_contra! hn'
    rw [show n = 0 by omega,Nat.cast_zero,mul_zero] at h100
    norm_num at h100
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnPos
  have hNPart (q : Q) : NP ≤ (S q).card ∧ N₀ ≤ (S q).card := by
    have h := (le_max_right (100 : ℝ) (max (NP : ℝ) N₀)).trans hB.le
    exact ⟨by exact_mod_cast ((le_max_left (NP : ℝ) N₀).trans (h.trans (hParts q))),
      by exact_mod_cast ((le_max_right (NP : ℝ) N₀).trans (h.trans (hParts q)))⟩
  have h48 : 48 ≤ εP * (β*n) := by
    exact (div_le_iff₀ hεP).mp ((le_max_left (48/εP) (8/ε)).trans
      ((le_max_right B _).trans hT.le)) |>.trans_eq (mul_comm _ _)
  have h8 : 8 ≤ ε * (β*n) := by
    exact (div_le_iff₀ hε).mp ((le_max_right (48/εP) (8/ε)).trans
      ((le_max_right B _).trans hT.le)) |>.trans_eq (mul_comm _ _)
  have hh : 100 ≤ h := by exact_mod_cast (h100.le.trans hd)
  have hhN : h ≤ n := by
    obtain ⟨v,_⟩ := card_pos.mp (by simpa [n] using hnPos : 0 < (univ : Finset V).card)
    have hk := G.supportGraph.degree_lt_card_verts v
    rw [← MultiGraph.degree_ofSimpleGraph,G.of_supportGraph hSimple,hReg] at hk
    exact hk.le
  let r := (h+99)/100
  have hrHi : 2*r ≤ h := by dsimp [r]; omega
  have hrLo : h ≤ 100*r := by dsimp [r]; omega
  have hrPos : 0 < r := by omega
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hrPos
  have hRoom : 16*a < r := by
    have ha' := ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnR.le)
    have hLo : (h : ℝ) ≤ 100*r := by exact_mod_cast hrLo
    have hL := hd.trans hLo
    have hlt : 16*(a : ℝ) < r := by linarith
    exact_mod_cast hlt
  have hSmall : (a : ℝ) ≤ εP * β^2 * n / 3200 := by
    have ha' := ha.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hnR.le)
    linarith
  have hBudget (q : Q) : (a : ℝ) ≤ εP * (S q).card := by
    have hβ₂ : β^2 ≤ β := by nlinarith
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβ₂ hnR.le) hεP.le
    have hn' := mul_le_mul_of_nonneg_left (hParts q) hεP.le
    nlinarith only [hSmall,hm,hn',show 0 ≤ εP*β^2*n by positivity]
  have hBound (q : Q) :
      ((8 + 16 * (n*a/r + 1) : ℕ) : ℝ) ≤ εP * (S q).card := by
    have hrL : β*n ≤ 100*(r : ℝ) := hd.trans (by exact_mod_cast hrLo)
    have hDiv : ((n*a/r : ℕ) : ℝ) * r ≤ (n : ℝ)*a := by
      exact_mod_cast Nat.div_mul_le_self (n*a) r
    have hL := mul_le_mul_of_nonneg_right hrL (show (0 : ℝ) ≤ (n*a/r : ℕ) by positivity)
    have hD : β * ((n*a/r : ℕ) : ℝ) ≤ 100*a := by
      apply le_of_mul_le_mul_right _ hnR
      nlinarith only [hL,hDiv]
    have hSmall' := mul_le_mul_of_nonneg_left hSmall (show 0 ≤ (1600 : ℝ) by norm_num)
    have hD' : 16 * ((n*a/r : ℕ) : ℝ) ≤ εP * (β*n)/2 := by
      apply le_of_mul_le_mul_left _ hβ
      nlinarith only [hD,hSmall']
    have hq := mul_le_mul_of_nonneg_left (hParts q) hεP.le
    push_cast
    linarith
  have hLocal (q : Q) (v : ↥(S q)) := boundary_core_support_degree_and_exterior G (S q) h a hReg
    _ le_rfl (hMin q) v
  have hReserve (q : Q) : (r : ℝ) ≤ (h : ℝ) - β / 4 * (S q).card := by
    have hM : ((S q).card : ℝ) ≤ n := by exact_mod_cast card_le_univ (S q)
    have hM' := mul_le_mul_of_nonneg_left hM hβ.le
    have hR : 2*(r : ℝ) ≤ h := by exact_mod_cast hrHi
    linarith
  obtain ⟨H,L,hPerfect,hPair,hRReg,hLeft,hRExp,hLDis,hLMatch,hLShape⟩ :=
    hPack P g h a r hReg hOdd hPartition hOrder hRoom (by omega)
      (fun q v hv => (hLocal q ⟨v,hv⟩).2) (fun q => (hNPart q).1)
      (fun q => ((mul_le_mul_of_nonneg_left
        (by exact_mod_cast card_le_univ (S q) : ((S q).card : ℝ) ≤ n) hβ.le)).trans hd)
      hReserve (fun q v => (hLocal q v).1.trans (hBudget q)) hExpand hBound hBudget
  let left : Finset (Copies G) := univ \ univ.biUnion H
  let R := boundaryGraphOfCopies G left
  let k := h-r
  have hkPos : 0 < h-r := by omega
  have hkR : ((h-r : ℕ) : ℝ) = (h : ℝ) - r := by exact_mod_cast (Nat.cast_sub (show r ≤ h by omega) : _)
  have hSmallF : (a : ℝ) ≤ ε * β*n/2 := by
    have hz := ha.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) hnR.le)
    linarith only [hz]
  have hError (i : Q) (e : ℝ) (he : ε ≤ e) : (a : ℝ) + 1 ≤ e * (S i).card := by
    have hεi := mul_le_mul_of_nonneg_left (hParts i) hε.le
    have hEi := mul_le_mul_of_nonneg_right he (show 0 ≤ ((S i).card : ℝ) by positivity)
    linarith only [hSmallF,h8,hεi,hEi]
  have hEight (i : Q) (e : ℝ) (he : ε ≤ e) : (8 : ℝ) ≤ e * (S i).card := by
    have hεi := mul_le_mul_of_nonneg_left (hParts i) hε.le
    have hEi := mul_le_mul_of_nonneg_right he (show 0 ≤ ((S i).card : ℝ) by positivity)
    linarith only [h8,hεi,hEi]
  have hkWide : β*n/2 ≤ (k : ℝ) := by
    have hr₀ : 2*(r : ℝ) ≤ h := by exact_mod_cast hrHi
    change β*n/2 ≤ ((h-r : ℕ) : ℝ)
    rw [hkR]
    linarith only [hd,hr₀]
  have haSmall : (a : ℝ) ≤ β*n/3200 := by
    have hh := ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnR.le)
    linarith only [hh]
  have hRMin (q : Q) (v : ↥(S q)) :
      k-a ≤ (R.supportGraph.induce (S q : Set V)).degree v :=
    lemma530_residual_core_degree G left k a (S q) hSimple hRReg
      (fun w hw => (hLocal q ⟨w,hw⟩).2) v
  have hExp (q : Q) : ExpandsInside (R.supportGraph.induce (S q : Set V)) μ σ univ :=
    expandsInside_mono_margin _ (min_le_left _ _) (hRExp q)
  have hRSimple (e : Sym2 V) : R.mult e ≤ 1 :=
    (boundary_graph_of_copies_mult_le G left e).trans (hSimple e)
  have hExt (i : Q) (v : V) (hv : v ∈ S i) : crossingIncidence R (S i) v ≤ a := by
    have hh : crossingIncidence R (S i) v ≤ crossingIncidence G (S i) v := by
      unfold crossingIncidence
      exact sum_le_sum (fun w _ => boundary_graph_of_copies_mult_le G left _)
    exact hh.trans (hLocal i ⟨v,hv⟩).2
  obtain ⟨_,_,hChoice⟩ := lemma530_four_odd_boundary_profiles P G left k L hLeft hLShape
  have hColor : Nonempty (R.EdgeColoring k) := by
    rcases hChoice with hBalance | ⟨q,hDominant,_,_⟩
    · obtain ⟨C,_⟩ := hBalFac P G left k a L hRReg hLeft hLDis hLMatch hLShape
        (fun i => ⟨(le_max_left _ _).trans (hNPart i).2,hOdd i,
          (show (a : ℝ) ≤ εB * (S i).card by linarith only [hError i εB (min_le_left _ _)])⟩)
        hRMin hExp (fun i => by
          have hi : ((S i).card : ℝ) ≤ n := by exact_mod_cast card_le_univ (S i)
          have hh := mul_le_mul_of_nonneg_left hi hβ.le
          dsimp [γ]
          linarith only [hh,hkWide]) hBalance
      exact ⟨C⟩
    · obtain ⟨L',hCover',hDis',hMatch',hShape',hCounts⟩ :=
        lemma530_four_odd_reindex_residual P G left k L hLeft hLDis hLMatch hLShape
      let ep (e : Copies R) := (P.part (ends R e).1,P.part (ends R e).2)
      have hDom' : 9*k < 10 * ((univ : Finset (Fin k)).filter (fun c =>
          (quotientIncidences ep (L' c) q).card = 3)).card := by
        have hEq : ((univ : Finset (Fin k)).filter (fun c =>
            (quotientIncidences ep (L' c) q).card = 3)) =
            tripleBoundaryColors (fun c => crossingCopies (ends G) (L c) (S q)) := by
          ext c
          have hReal (e : Copies G) (he : e ∈ L c) : e ∈ P.real G :=
            ((hLeft e).mpr (mem_biUnion.mpr ⟨c,mem_univ _,he⟩)).2
          simp only [mem_filter,mem_univ,true_and,tripleBoundaryColors]
          change (quotientIncidences ep (L' c) q).card = 3 ↔
            (crossingCopies (ends G) (L c) (P.shore {q})).card = 3
          have he : (quotientIncidences ep (L' c) q).card =
              (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) q).card :=
            hCounts c q
          rw [he,lemma530_joining_boundary_eq P G (L c) hReal q]
        rwa [hEq]
      have hεD' : ε ≤ εD := (min_le_right _ _).trans (min_le_left _ _)
      have hεF' : ε ≤ εF := (min_le_right _ _).trans (min_le_right _ _)
      have hPartSize (i : Q) : ((S i).card : ℝ) ≤ n := by exact_mod_cast card_le_univ (S i)
      have hαPart (i : Q) : α * (S i).card ≤ β*n/8 := by
        have hh := mul_le_mul_of_nonneg_left (hPartSize i) hα.le
        dsimp [α] at hh ⊢
        linarith only [hh]
      obtain ⟨r',J,T',hr',hJPerfect,hJDis,hReg',hRemain,hExp',hDisT,hMatchT,hStarT⟩ :=
        hDominantPack P R k a L' q hRReg hOrder hOdd (fun e => by simpa only [mem_univ,true_and] using hCover' e)
          hDis' hMatch' hShape' hDom' hExt
          (fun i => ((le_max_left _ _).trans (le_max_right _ _)).trans (hNPart i).2)
          (fun i => (hαPart i).trans (by linarith only [hkWide,show 0 ≤ β*n by positivity]))
          (fun i => by linarith only [hαPart i,hkWide])
          (fun i v => ((boundary_core_support_degree_and_exterior R (S i) k a hRReg _ le_rfl (hRMin i) v).1).trans
            (by linarith only [hError i εD hεD']))
          hExp (fun i => ⟨hEight i εD hεD',by linarith only [hError i εD hεD']⟩)
      let F' : Finset (Copies R) := univ \ univ.biUnion J
      let k' := k-r'
      have hk' : β*n/4 ≤ (k' : ℝ) := by
        have hrR : 10*(r' : ℝ) < k := by exact_mod_cast hr'
        change β*n/4 ≤ ((k-r' : ℕ) : ℝ)
        rw [Nat.cast_sub (show r' ≤ k by omega)]
        linarith only [hkWide,hrR]
      have hPositive : 0 < k' := by
        have hh : 0 < (k' : ℝ) := (by positivity : 0 < β*n/4).trans_le hk'
        exact_mod_cast hh
      have h10 : 10*a ≤ k' := by
        exact_mod_cast (show (10:ℝ)*a ≤ (k' : ℝ) by linarith only [hk',haSmall])
      have hPart (i : Q) :
          let m := (S i).card + if i = q then 3 else 1
          Odd (S i).card ∧ NF ≤ m ∧ α * (m : ℝ) ≤ k' ∧ α * (m : ℝ) ≤ (S i).card ∧
            (a:ℝ) + 1 ≤ εF*m := by
        intro m
        have hLo : (S i).card ≤ m := Nat.le_add_right _ _
        have hHi : m ≤ 2*n := by
          have hn₀ : 3 ≤ n := by
            have hh : (100:ℝ) < n := h100.trans_le (by nlinarith only [hβOne,hnR.le])
            exact_mod_cast (show (3:ℝ) ≤ n by linarith only [hh])
          have hh := card_le_univ (S i)
          dsimp only [m]
          split <;> omega
        have hBound : α * (m : ℝ) ≤ β*n/4 := by
          have hz := mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ 2*n by exact_mod_cast hHi) hα.le
          dsimp [α] at hz ⊢
          linarith only [hz]
        exact ⟨hOdd i,((le_max_right _ _).trans ((le_max_right _ _).trans (hNPart i).2)).trans hLo,
          hBound.trans hk',hBound.trans (by linarith only [hParts i,show 0 ≤ β*n by positivity]),
          (hError i εF hεF').trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hLo) hεF.le)⟩
      have hRanges (i : Q) : σ₂ * (S i).card ≤ (k' : ℝ)/10 ∧ (k' : ℝ) < (μ₂ * (S i).card)^2 := by
        constructor
        · have hh := mul_le_mul_of_nonneg_left (hPartSize i) hβ.le
          dsimp [σ₂]
          linarith only [hh,hk']
        · have hLarge := (le_max_right (T/β) (1/(μ₂*β)^2)).trans_lt hN'
          have hL := (div_lt_iff₀ (by positivity : 0 < (μ₂*β)^2)).mp hLarge
          have hQuad : (n : ℝ) < (μ₂*(β*n))^2 := by
            have h' := mul_lt_mul_of_pos_left hL hnR
            nlinarith only [h']
          have hS : (μ₂*(β*n))^2 ≤ (μ₂ * (S i).card)^2 := by gcongr; exact hParts i
          have hh : (k' : ℝ) ≤ n := by
            exact_mod_cast ((Nat.sub_le k r').trans (Nat.sub_le h r)).trans hhN
          exact hh.trans_lt (hQuad.trans_le hS)
      obtain ⟨D,_⟩ := hDomFac P q R F' k' a T' hOrder hReg' hRemain hDisT hStarT hPositive h10
        hPart (fun i => lemma530_residual_core_degree R F' k' a (S i) hRSimple hReg' (hExt i))
        (fun i => expandsInside_mono_margin _ (min_le_left ν'' σ₂) (hExp' i)) hRanges
      obtain ⟨C,_⟩ := boundary_restore_deleted_palette R k hRReg (by simp; omega) J hJPerfect hJDis
        (by simpa only [Fintype.card_fin] using (⟨D⟩ : Nonempty ((boundaryGraphOfCopies R F').EdgeColoring k')))
      exact ⟨C⟩
  exact boundary_restore_deleted_palette G h hReg (by simp; omega) H hPerfect hPair
    (by simpa only [Fintype.card_fin] using hColor)

/-- In an even vertex partition with at most four parts, the numbers
of odd parts allowed by parity are zero, two, and four. -/
theorem lemma530_odd_part_count {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]
    (U : Q → Finset V) (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hCover : univ.biUnion U = univ) (hEven : Even (Fintype.card V))
    (hOrder : Fintype.card Q ≤ 4) :
    let T := (univ : Finset Q).filter (fun q => Odd (U q).card)
    T.card = 0 ∨ T.card = 2 ∨ T.card = 4 := by
  intro T
  have hSum : ∑ i, (U i).card = Fintype.card V := by
    rw [← card_biUnion (fun _ _ _ _ hn => hDis hn),hCover,card_univ]
  have hMod (i : Q) : (U i).card % 2 = if Odd (U i).card then 1 else 0 := by
    by_cases hi : Odd (U i).card
    · rw [ite_eq_left hi]
      exact Nat.odd_iff.mp hi
    · rw [ite_eq_right hi]
      exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp hi)
  have hT : T.card = ∑ i, if Odd (U i).card then 1 else 0 := card_filter _ _
  have hParity : T.card % 2 = 0 := by
    rw [hT,← Finset.sum_congr rfl (fun i _ => hMod i),← Finset.sum_nat_mod,hSum]
    exact Nat.even_iff.mp hEven
  have hCard := (card_le_univ T).trans hOrder
  omega

set_option maxHeartbeats 900000 in
/-- Proposition 5.30. Factor the graph covered by the enlarged parts
of Lemma 5.27. In the four-odd-part case the reserved matching or star
gives the physical boundary forests through Lemma 5.29. -/
theorem chen_shan_proposition530 (β ν τ : ℝ)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ β/8) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q] [Nonempty Q]
        (G : MultiGraph V) (U : Q → Finset V) (h a r₀ : ℕ),
      let n := Fintype.card V
      N ≤ n → Even n → β*n ≤ (h : ℝ) → (a : ℝ) ≤ δ*n →
      G.IsRegularOfDegree h → G.NoOddOverfull h → (∀ x, G.mult x ≤ 1) →
      3 ≤ Fintype.card Q → Fintype.card Q ≤ 4 →
      (Pairwise fun i j => Disjoint (U i) (U j)) → univ.biUnion U = univ →
      (∀ q, β*n ≤ (U q).card) →
      (∀ q v, h-a ≤ (G.supportGraph.induce (U q : Set V)).degree v) →
      (∀ q, ExpandsInside (G.supportGraph.induce (U q : Set V)) ν τ univ) →
      4*h ≤ 5*r₀ →
      (Fintype.card Q = 4 → (∀ q, Odd (U q).card) →
        ∃ F : SimpleGraph Q,
          ((∀ i, ∃! j, F.Adj i j) ∨ ∃ c, ∀ i j, F.Adj i j ↔ i ≠ j ∧ (i = c ∨ j = c)) ∧
          (∀ A : Finset Q, r₀ * OddCutDeficit.cutEdges F A ≤ G.cutSize (A.biUnion U)) ∧
          ∀ b ∈ F.edgeFinset, r₀ ≤ (ordinaryJoiningBundle G.supportGraph U b).card) →
      ∃ C : G.EdgeColoring h, C.IsFactorization := by
  obtain ⟨δ₀,N₀,hδ₀,hCase₀⟩ := chen_shan_proposition530_all_even_parts.{u,l} β ν τ hβ hβOne hν hντ hτ
  obtain ⟨δ₂,N₂,hδ₂,hCase₂⟩ := chen_shan_proposition530_two_odd_parts.{u,l} β ν τ hβ hβOne hν hντ hτ
  obtain ⟨δ₄,N₄,hδ₄,hCase₄⟩ := chen_shan_proposition530_four_odd.{u,l} β ν τ hβ hβOne hν hντ hτ
  let δ := min (β/2600) (min δ₀ (min δ₂ δ₄))
  refine ⟨δ,max N₀ (max N₂ N₄),lt_min (by positivity) (lt_min hδ₀ (lt_min hδ₂ hδ₄)),?_⟩
  intro V Q _ _ _ G U h a r₀ n hn heven hd ha hReg hNo hSimple hLo hHi hDis hCover hSize hMin hExp
    hMass hReserve
  have hSmall (ε : ℝ) (he : δ ≤ ε) : (a : ℝ) ≤ ε*n :=
    ha.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
  let T := (univ : Finset Q).filter (fun i => Odd (U i).card)
  have hT (q : Q) : q ∈ T ↔ Odd (U q).card := by simp [T]
  have hCount : T.card = 0 ∨ T.card = 2 ∨ T.card = 4 :=
    lemma530_odd_part_count U hDis hCover heven hHi
  rcases hCount with h0 | h2 | h4
  · have hEven (q : Q) : Even (U q).card := by
      apply Nat.not_odd_iff_even.mp
      intro h
      exact notMem_empty q (card_eq_zero.mp h0 ▸ (hT q).mpr h)
    exact hCase₀ G U h a ((le_max_left _ _).trans hn) hd
      (hSmall _ ((min_le_right _ _).trans (min_le_left _ _))) hReg hNo hSimple
      hHi hDis hCover (fun q => ⟨hEven q,hSize q⟩) hMin hExp
  · obtain ⟨i,j,hnij,hT'⟩ := card_eq_two.mp h2
    have hOdd (q : Q) : Odd (U q).card ↔ i = q ∨ j = q := by
      rw [← hT,hT',mem_insert,mem_singleton]
      exact or_congr eq_comm eq_comm
    exact hCase₂ G U h a i j (((le_max_left _ _).trans (le_max_right _ _)).trans hn) hd
      (hSmall _ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      hReg hNo hSimple hLo hHi hDis hCover hnij hOdd hSize hMin hExp
  · have hOrder : Fintype.card Q = 4 := by
      have hh := card_le_univ T
      omega
    have hAll : T = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,hOrder,h4])
    have hOdd (q : Q) : Odd (U q).card := (hT q).mp (hAll.symm ▸ mem_univ q)
    obtain ⟨F,hF,hCuts,hBundles⟩ := hReserve hOrder hOdd
    let g := G.supportGraph
    have he : MultiGraph.ofSimpleGraph g = G := G.of_supportGraph hSimple
    let P := ordinaryQuotient U
    have hShore (q : Q) : P.shore {q} = U q := ordinary_quotient_shore_eq U hDis hCover q
    have hExt (i : Q) (v : V) (hv : v ∈ U i) : crossingIncidence G (U i) v ≤ a :=
      (boundary_core_support_degree_and_exterior G (U i) h a hReg _ le_rfl (hMin i) ⟨v,hv⟩).2
    have hA : 2600*a ≤ h := by
      have hh := hSmall (β/2600) (min_le_left _ _)
      exact_mod_cast (show (2600:ℝ)*a ≤ h by linarith only [hh,hd])
    have hPart := chen_shan_lemma529 g U F hOrder hF hDis hCover hOdd h a r₀
      (he.symm ▸ hReg) (he.symm ▸ hNo) (by rw [he]; exact hExt) (by rw [he]; exact hCuts)
      hBundles hA hMass
    let Factor (M : MultiGraph V) := ∃ C : M.EdgeColoring h, C.IsFactorization
    apply (congrArg Factor he).mp
    have hTransport (i : Q) :
        (∀ v : ↥(P.shore {i}), h-a ≤ ((MultiGraph.ofSimpleGraph g).supportGraph.induce
          (P.shore {i} : Set V)).degree v) ∧
        ExpandsInside ((MultiGraph.ofSimpleGraph g).supportGraph.induce (P.shore {i} : Set V)) ν τ univ := by
      rw [he]
      let p (S : Finset V) := (∀ v : ↥S, h-a ≤ (G.supportGraph.induce (S : Set V)).degree v) ∧
        ExpandsInside (G.supportGraph.induce (S : Set V)) ν τ univ
      exact (congrArg p (hShore i)).mpr (show p (U i) from ⟨hMin i,hExp i⟩)
    exact hCase₄ P g h a (((le_max_right _ _).trans (le_max_right _ _)).trans hn) hd
      (hSmall _ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      (he.symm ▸ hReg) hOrder (fun i => by dsimp only; rw [hShore i]; exact hOdd i) hPart
      (fun i => by dsimp only; rw [hShore i]; exact hSize i)
      (fun i => (hTransport i).1) (fun i => (hTransport i).2)

end OverfullWork.ChenShan
