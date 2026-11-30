module

public import OverfullWork.ChenShanHamiltonianRecutWalk
public import OverfullWork.ChenShanRobustPurePartition

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedClusterQuotient DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v

/-- At fixed density, one shore-order threshold suffices for the pure partition,
the divisible recut, and the cleaned marked walk. The threshold is uniform over
all profile families whose size is at most linear in the shore order. -/
theorem exists_cleaned_recut_walk_at_fixed_density
    (ν τ α densityCut θMax profileRate : ℝ) (kMin f bClean bOther : ℕ)
    (Labels T : Type*) [Fintype Labels] [Fintype T] [Nonempty Labels] [Nonempty T]
    (κ tol εMax profileError : ℝ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hθMax : 0 < θMax) (hRate : 0 < profileRate) (hf : 0 < f)
    (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hκ : 0 < κ) (hκOne : κ ≤ 1) (htol : 0 < tol)
    (hεMax : 0 < εMax) (hProfile : 0 < profileError) :
    let L := ⌈72/(ν/4)^4⌉₊
    ∃ N K : ℕ, ∀ {V : Type u} {X : Type v} [Fintype V] [Fintype X]
      (D : Digraph V) (a : V → Bool) (profiles : X → Finset V) (m₀ : ℕ),
      N ≤ m₀ → (∀ bit, Fintype.card (Side a bit) = m₀) →
      (∀ x y, D.Adj x y → a y = !a x) → (∀ x y, D.Adj x y → D.Adj y x) →
      BipartiteExpandsAt D a ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
      (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
      (Fintype.card X:ℝ) ≤ profileRate*(m₀:ℝ) →
      ∃ (I : Type u) (hI : Fintype I), letI := hI
        ∃ (H : Digraph V) (owner : V → Option I) (p : I → Bool)
          (base : Fin (Fintype.card I) ≃ I) (M h b : ℕ),
          kMin ≤ Fintype.card I ∧ Fintype.card I ≤ K ∧
          0 < h ∧ (∀ bit, Fintype.card (Side p bit) = h) ∧
          (∀ i, (cluster owner i).card = M) ∧
          (∀ x i, owner x = some i → a x = p i) ∧
          b = bOther*(12*h*Fintype.card (Labels × Fin f × T)*(2*(L+1))) ∧
          (∀ bit, (((exceptional owner).filter (fun x => a x = bit)).card:ℝ) ≤ 8*θMax*(m₀:ℝ)) ∧
          ∀ ready, RecutBoundaryChoice owner a p b ready →
          HamiltonianRecutWalkOutput (Labels := Labels) (T := T) D H owner a p base profiles
            f L M h b κ tol profileError ready := by
  intro L
  let q := Fintype.card (Labels × Fin f × T)
  let visits := 2*(L+1)
  let _ : Nonempty (Fin f) := ⟨⟨0,hf⟩⟩
  have hq : 0 < q := Fintype.card_pos
  have hv : 0 < visits := by dsimp [visits]; omega
  obtain ⟨ε,hε,hεMax',Nclean,hClean⟩ := exists_cleaned_recut_walk_on_hamiltonian_quotient.{u,v}
    f L bClean Labels T hf κ tol (min εMax (densityCut/4)) profileError
    hbClean hκ hκOne htol (lt_min hεMax (by positivity)) hProfile
  let regularity := min (ε/(12*f)) (min (ε/8) (densityCut/32))
  have hRegPos : 0 < regularity := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨θ,η,hθ,hθMax',hθHalf,hη,hηReg,_,Npart,Kpart,hPart⟩ :=
    exists_hamiltonian_partition_at_fixed_density.{u}
      ν τ α densityCut θMax regularity kMin hν hα hαOne hντ hτα hd hdν hdα hθMax hRegPos
  let K := max Kpart 1
  have hK : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  obtain ⟨Nsample,hSample⟩ := hClean (4*profileRate*(K:ℝ)) (by positivity)
  let capMax := bOther*(12*K*q*visits)+6*q*visits
  let Nrecut := 2*K*max (2*capMax) (max Nsample (3*f*Nclean)+capMax)
  refine ⟨max Npart Nrecut,K,?_⟩
  intro V X _ _ D a profiles m₀ hN hSides hCross hSym hExp hDeg hProfileCount
  obtain ⟨I,hI,owner,p,H,M,h,base,_,hMin,hUpper,hSize,hMap,hSide,hExc,_,hHSym,_,
    hReduced,hReducedDeg,hCycle,hWalk,hPairs⟩ :=
    hPart D a m₀ ((le_max_left _ _).trans hN) hSides hCross hSym hExp hDeg
  let _ := hI
  obtain ⟨hr,hrt,hWidth,hSmall,hOut,hWalkSize⟩ := hWalk
  have hh : 0 < h := by omega
  have hCard := side_card_add p
  rw [hSide false,hSide true] at hCard
  have hIK := hUpper.trans (le_max_left Kpart 1)
  have hhK : h ≤ K := by omega
  let oldE := ((exceptional owner).filter (fun x => a x = false)).card
  have hMass : m₀ = h*M+oldE := by
    simpa only [hSides false,hSide false,add_comm,mul_comm,oldE] using
      (quotient_side_order_eq owner M a p hSize hMap false)
  have hOld : 2*oldE ≤ m₀ := by
    have hFrac := mul_le_mul_of_nonneg_right hθHalf (Nat.cast_nonneg (α := ℝ) m₀)
    have hBound := hExc false
    change (oldE:ℝ) ≤ _ at hBound
    exact_mod_cast (show (2:ℝ)*(oldE:ℝ) ≤ (m₀:ℝ) by linarith only [hFrac,hBound])
  let b := bOther*(12*h*q*visits)
  have hLarge : Nrecut ≤ m₀ := (le_max_right _ _).trans hN
  obtain ⟨hb,_,hDiv,hRoom,hCount⟩ :=
    hamiltonian_recut_room K h M m₀ oldE q visits f bOther Nsample Nclean (Fintype.card X)
      profileRate hK hh hq hv hbOther hhK hMass hOld hRate.le hProfileCount hLarge
  have hηd : η ≤ densityCut/32 := hηReg.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη8 : η ≤ ε/8 := hηReg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηf : η ≤ ε/(12*f) := hηReg.trans (min_le_left _ _)
  have hScale : ((3*f:ℕ):ℝ)*(2*(2*η)) ≤ ε := by
    have hp : (0:ℝ) < 12*(f:ℝ) := by positivity
    have hh' := (le_div_iff₀ hp).mp hηf
    push_cast
    nlinarith only [hh']
  have hDensity : densityCut/2+ε ≤ (densityCut-η)-3*(2*η) := by
    have he := hεMax'.trans (min_le_right _ _)
    linarith only [he,hηd,hd]
  refine ⟨I,hI,H,owner,p,base,M,h,b,hMin,hIK,hh,hSide,hSize,hMap,rfl,?_,?_⟩
  · intro bit
    exact (hExc bit).trans (by gcongr)
  intro ready hBoundary
  exact hSample D H owner a p base profiles M h m₀ b
    ⌈(ν/4)*(h:ℝ)⌉₊ ⌈(2*τ)*(h:ℝ)⌉₊ (2*η) (densityCut-η) (densityCut/2) ready
    hSides hSide hSize hMap (fun i j hij => (hPairs i j hij).1)
    (quotient_symmetric H owner hHSym) hCycle hr hrt hWidth hSmall hWalkSize hReduced
    (fun i => hOut.trans (hReducedDeg i).2)
    (fun i => (by omega : 2*⌈(2*τ)*(h:ℝ)⌉₊ ≤ ⌈(α/2)*(h:ℝ)⌉₊).trans (hReducedDeg i).1)
    hb hDiv hRoom hCount (by positivity) (by linarith only [hηd,hd,hdα,hαOne])
    (by linarith only [hηd,hd]) hScale (by linarith only [hη8]) hDensity
    (fun i j hij => (hPairs i j hij).2) hBoundary

end OverfullWork.ChenShan.ExpandedCycleVisit
