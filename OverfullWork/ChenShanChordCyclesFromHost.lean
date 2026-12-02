module

public import OverfullWork.ChenShanChordCompletionScales
public import OverfullWork.ChenShanChordReserveFromHost
public import OverfullWork.ChenShanRecutChordCycles

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v

/-- The original exterior choices, the recut, and the chord
completion refer to the same selected special path systems. -/
def RecutSpecialPathsWithChordCycles
    {W V I : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V)
    {side : W → Bool} {ν τ α d ε θMax d₀ : ℝ} {kMin K f L cellMin bOther m₀ k g : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Unit × Fin f × T)) L cellMin bOther m₀)
    (param : ChordReserveParameters (d₀/2)) (εFinal ξ : ℝ) : Prop :=
  let mB := R.m/(3*R.h*f)
  let retained := (R.shore false).map emb ∪ (R.shore true).map emb
  let e : retained = (retainedᶜ)ᶜ := (compl_compl retained).symm
  ∃ rounds : SpecialFactorRounds (Fintype.card (Copy (Fin f) I)) f
      (Fintype.card (Unit × Fin f × T)) (2*(L+1)) g mB param.ρ ξ,
  ∃ paths : RecutSpecialPathRealization emb H M R k rounds.r₃ rounds.rDiamond εFinal d₀,
    RecutChordCycleCompletion (Z := retainedᶜ) (r₁ := rounds.r₁) (r₂ := rounds.r₂) (r := rounds.r) param
      (paletteWitnessCastCore e paths.finePaths) (paletteWitnessCastCore e paths.coarsePaths)
      (paths.reserve 0)

set_option maxHeartbeats 3500000 in
/-- Choose all chord-completion scales before regularity, and complete
the chord stage on the exact reserve returned by the host construction. -/
theorem exists_uniform_recut_chord_completion
    (ρ : ℝ) (hρ : 0 < ρ) (hρOne : ρ ≤ 1)
    (g L userFloor : ℕ) (hg : 802 ≤ g) :
    ∃ f floor : ℕ, userFloor ≤ f ∧ 0 < f ∧ 7 ∣ f ∧
      ∀ {W : Type u} {V : Type v} {I : Type u} {T : Type}
        [Fintype W] [Fintype V] [Fintype I] [Fintype T]
        (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V)
        {side : W → Bool} {ν τ α d ε θMax d₀ : ℝ} {kMin K cellMin bOther m₀ k : ℕ}
        (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
          kMin K f (Fintype.card (Unit × Fin f × T)) L cellMin bOther m₀)
        (param : ChordReserveParameters (d₀/2)) (εFinal ξ : ℝ),
        Fintype.card T = f → f ≤ kMin → floor ≤ cellMin →
        param.ρ = ρ → param.ηB ≤ param.ρ/1024 →
        RecutSpecialPathsWithChord (T := T) emb H M R param εFinal ξ (k := k) (g := g) →
        RecutSpecialPathsWithChordCycles (T := T) emb H M R param εFinal ξ (k := k) (g := g) := by
  obtain ⟨N,hComplete⟩ := exists_chord_cycles_of_recut.{v} ρ hρ hρOne
  obtain ⟨f,floor,hFloor,hf,hDiv,hFine,hWinding,hSlots,hScale⟩ :=
    exists_uniform_chord_completion_scales ρ hρ g (2*(L+1)) N userFloor hg
  have hSeven : 7 ∣ f := (dvd_mul_right 7 g).trans ((dvd_mul_right (7*g) (g-1)).trans hDiv)
  refine ⟨f,floor,hFloor,hf,hSeven,?_⟩
  intro W V I T _ _ _ _ emb H M side ν τ α d ε θMax d₀ kMin K cellMin bOther m₀ k
    R param εFinal ξ hT hMin hCell hρEq hη hIn
  obtain ⟨rounds,paths,hReserve⟩ := hIn
  let q := Fintype.card (Unit × Fin f × T)
  let t := Fintype.card (Copy (Fin f) I)
  let mB := R.m/(3*R.h*f)
  let retained := (R.shore false).map emb ∪ (R.shore true).map emb
  let e : retained = (retainedᶜ)ᶜ := (compl_compl retained).symm
  have hq : q = f*f := by simp [q,hT]
  have hρ' : ρ = param.ρ := hρEq.symm
  obtain ⟨⟨nums⟩,hmB,hCore⟩ := R.chord_completion_numbers hq hf hSeven hMin hCell
    (hρ' ▸ hScale) rounds
  have hWidthF : f*(2*(t/(2*f))) = t := by
    have hCount : t = f*(Fintype.card I*3) := by
      simp [t,Fintype.card_prod,Fintype.card_fin,show Fintype.card ExpandedCycleVisit = 3 by decide]
    have hh : Fintype.card I = 2*R.h := by
      have h := side_card_add R.side
      rw [R.side_card false,R.side_card true] at h
      omega
    have hSize : t = (2*f)*(3*R.h) := by rw [hCount,hh]; ring
    calc
      f*(2*(t/(2*f))) = f*(2*(3*R.h)) := by rw [hSize,Nat.mul_div_cancel_left _ (by positivity)]
      _ = t := by rw [hSize]; ring
  have hCard : Fintype.card ↥((retainedᶜ)ᶜ) = 2*R.m := by
    rw [Fintype.card_coe,compl_compl]
    change ((R.shore false).map emb ∪ (R.shore true).map emb).card = 2*R.m
    rw [card_union_of_disjoint ((disjoint_map emb).mpr R.shore_disjoint),card_map,card_map,
      show (R.shore false).card = R.m from R.shore_card false,
      show (R.shore true).card = R.m from R.shore_card true,two_mul]
  obtain ⟨hε,hDensity⟩ := chord_completion_centre_of_rounds param hη rounds nums.rounding_room
  have hR₂ : rounds.r₂ = rounds.r*(96*(2*(L+1))*g^2*(f*(2*(t/(2*f))))) := by
    rw [hWidthF,rounds.second_eq]
    ring
  have hBatch : nums.batches*10 = f*(f*(2*(t/(2*f)))) := by rw [hWidthF]; exact nums.batch_size
  have hPC : Fintype.card T*nums.t = f*(2*(t/(2*f))) := by rw [hT,hWidthF]; exact nums.styles
  have hm : 0 < mB/(4*(2*(L+1))) := by
    apply Nat.pos_of_ne_zero
    intro hZero
    have he : mB = (4*(2*(L+1)))*(mB/(4*(2*(L+1)))) := hmB
    have h : 24*f ≤ 8*g^2*mB := nums.scale_large
    rw [hZero,mul_zero] at he
    rw [he,mul_zero] at h
    exact (not_le_of_gt (Nat.mul_pos (by decide) hf)) h
  have hStyle : (mB/Fintype.card T)*f ≤ 2*g^2*mB := by rw [hT]; exact nums.style_small
  have hBudget : rounds.r*(f*(2*(t/(2*f))))*f^2 ≤ mB := by
    rw [hWidthF]
    exact nums.cycle_budget
  refine ⟨rounds,paths,?_⟩
  exact hComplete (d := L+1) param (paletteWitnessCastCore e paths.finePaths)
    (paletteWitnessCastCore e paths.coarsePaths) (paths.reserve 0) (param.ρ/512)
    hg nums.u_pos nums.windings (by omega) hm hmB hR₂ nums.fine_rounds hPC
    nums.scale_large hFine hBatch nums.pair_count nums.count_pos
    (by rw [hCard,hCore]; exact nums.core_large) (by rwa [hT]) hStyle
    nums.minimum_size hε (by rw [hρEq]) (by rw [←hρEq]; exact hDensity)
    (by rw [←hρEq]; exact nums.footprint) hBudget hWinding hReserve

set_option maxHeartbeats 3500000 in
/-- C.1(ii) starting at the original host. The original exterior choices,
all three replacement packs, and the marked chord cycles share one
recut and one set of parameters. -/
theorem exists_sampled_recut_chord_cycles_from_host
    (ν τ α densityCut : ℝ) (kMin cellMin bClean bOther z g : ℕ) (hg : 802 ≤ g)
    (β θ₀ C degreeRate ηMax d₀ ηBMax ρMax : ℝ) (hηB : 0 < ηBMax)
    (hρMax : 0 < ρMax) (hρSmall : ρMax ≤ d₀^2/2048)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate) (hηMax : 0 < ηMax)
    (hd₀ : 0 < d₀) (hd₀One : d₀ ≤ 1)
    (hFloor : d₀ ≤ (min (densityCut/4) ((α/4)/4)/4)/40)
    (extraCell : ℕ → ℝ → ℕ → ℕ := fun _ _ _ => 0) :
    let L := ⌈72/(ν/4)^4⌉₊
    ∃ f ≥ 1, 7 ∣ f ∧ ∃ param : ChordReserveParameters (d₀/2), param.ηB ≤ ηBMax ∧ param.ρ ≤ ρMax ∧
      ∃ εFinal : ℝ, 0 < εFinal ∧
        ∃ Hmin : ℕ, 0 < Hmin ∧
        ∃ θMax ε ξ cap : ℝ, 0 < ε ∧ 0 < ξ ∧ 0 < cap ∧
        ∃ N K Nk : ℕ,
        ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V] [Nonempty V]
          (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
          (M : MultiGraph V) (side : W → Bool) (m₀ k a : ℕ) (special : Finset V),
          let D : Digraph W := ⟨fun x y => H.Adj (emb x) (emb y)⟩
          let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
          N ≤ m₀ → Nk ≤ k → (a:ℝ) ≤ cap*k →
          (∀ bit, Fintype.card (Side side bit) = m₀) →
          (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
          BipartiteExpandsAt D side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
          (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
          (k:ℝ) ≤ degreeRate*m₀ → (Fintype.card V:ℝ) ≤ C*k →
          Even (Fintype.card V) →
          (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
          (∀ v ∈ A false ∪ A true, M.degree v ≤ a) → Nonempty (M.EdgeColoring k) →
          (∀ x ∉ A false ∪ A true, x ∉ special →
            β*k ≤ (M.degreeInto (A false ∪ A true) x:ℝ) ∧
            (M.degreeInto (A false ∪ A true) x - (M.neighboursInto (A false ∪ A true) x).card ≤ a ∨
              β*k ≤ min ((M.neighboursInto (A false) x).card:ℝ)
                ((M.neighboursInto (A true) x).card:ℝ))) →
          special.card ≤ z →
          ∃ (I : Type u) (hI : Fintype I), letI := hI
            ∃ rMin ≥ kMin, ∃ minCell ≥ cellMin, extraCell f param.ρ K ≤ minCell ∧
            ∃ R : FixedDensityRecut (I := I) D side ν τ α (densityCut/2) ε θMax
              rMin K f (Fintype.card (Unit × Fin f × Fin f)) L minCell bOther m₀,
            k ≤ 2*R.m ∧
            RecutSpecialPathsWithChordCycles (T := Fin f) emb H M R param εFinal ξ (k := k) (g := g) := by
  intro L
  let ρ := chordReserveBaseDensity (d₀/2) ρMax
    (paletteReplacementFraction (d₀/2)) (4*(2*(L+1)))
  have hρ : 0 < ρ := chordReserveBaseDensity_pos _ _ _ _ (by positivity) hρMax
    (paletteReplacementFraction_pos (by positivity)) (by positivity)
  have hρOne : ρ ≤ 1 := (chordReserveBaseDensity_le _ _ _ _).trans (by linarith)
  obtain ⟨f,floor,hF,hf,hSeven,hCycles⟩ :=
    exists_uniform_recut_chord_completion.{u,v} ρ hρ hρOne g L ⌈512/d₀^2⌉₊ hg
  let cut := max cellMin floor
  let low := max kMin f
  have hDense : 512 ≤ d₀^2*((f*(low*3):ℕ):ℝ) := by
    have he : 512/d₀^2 ≤ (f:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hF)
    have hQ := (div_le_iff₀ (sq_pos_of_pos hd₀)).mp he
    have hh : 0 < low*3 := Nat.mul_pos (hf.trans_le (le_max_right _ _)) (by decide)
    have hMul : f ≤ f*(low*3) := Nat.le_mul_of_pos_right _ hh
    exact (by simpa only [mul_comm] using hQ : 512 ≤ d₀^2*(f:ℝ)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hMul) (sq_nonneg _))
  letI : Nonempty (Fin f) := ⟨⟨0,hf⟩⟩
  obtain ⟨param,hρEq,hη,hηSmall,εFinal,hFinal,Hmin,hHmin,θMax,ε,ξ,cap,hε,hξ,hCap,N,K,Nk,hHost⟩ :=
    exists_sampled_recut_chord_reserve_from_host.{u,v} ν τ α densityCut
      low f cut bClean bOther z g (Fin f) β θ₀ C degreeRate ηMax d₀ ηBMax ρMax
      hηB hρMax hρSmall hν hα hαOne hντ hτα hd hdν hdα hf hbClean hbOther hβ hβOne hθ hθβ hC
      hDegreeRate hηMax hSeven hd₀ hd₀One hDense hFloor (extraCell f ρ)
  have hBoundρ : param.ρ ≤ ρMax := by
    rw [hρEq]
    unfold chordReserveBaseDensity
    exact min_le_left _ _
  refine ⟨f,hf,hSeven,param,hη,hBoundρ,εFinal,hFinal,Hmin,hHmin,θMax,ε,ξ,cap,hε,hξ,hCap,N,K,Nk,?_⟩
  intro W V _ _ _ emb H _ M side m₀ k a special D A
    hN hK ha hSides hCross hExp hMin hUpper hBound hEven hReg hCore hColour hRows hz
  obtain ⟨I,hI,minCell,hCell,hExtraCell,R,hSize,hReserve⟩ := hHost emb H M side m₀ k a special
    hN hK ha hSides hCross hExp hMin hUpper hBound hEven hReg hCore hColour hRows hz
  let _ := hI
  have hfMin : f ≤ max (max (max low (2*Hmin)) (max ⌈16/α⌉₊ ⌈16/ν⌉₊))
      (coarsePaletteClusterThreshold param.ρ α (β/2) (θ₀/(2^16*((z:ℝ)+1))^z)) :=
    (le_max_right kMin f).trans ((le_max_left low _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨I,hI,_,(le_max_left kMin f).trans ((le_max_left low _).trans
      ((le_max_left _ _).trans (le_max_left _ _))),
    minCell,(le_max_left _ _).trans hCell,(by simpa only [hρEq] using hExtraCell),R,hSize,?_⟩
  exact hCycles emb H M R param εFinal ξ (Fintype.card_fin f) hfMin
    ((le_max_right _ _).trans hCell) hρEq hηSmall hReserve

end OverfullWork.ChenShan.ExpandedCycleVisit
