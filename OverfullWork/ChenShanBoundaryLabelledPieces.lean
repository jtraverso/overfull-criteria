module

public import OverfullWork.ChenShanBoundarySecondStage
public import OverfullWork.CopyColouringExtraction

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

/-- Turn a finite family of labelled edges into a loopless multigraph
without identifying the labels of parallel copies. -/
noncomputable def boundaryLabelledGraph {E W : Type*} [Fintype E] [DecidableEq W]
    (ends : E → W × W) (hLoop : ∀ e, (ends e).1 ≠ (ends e).2) : MultiGraph W where
  mult p := (univ.filter (fun e => s((ends e).1,(ends e).2) = p)).card
  loopless p hp := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro e _ he
    exact hLoop e (Sym2.mk_isDiag_iff.mp (he ▸ hp))

theorem boundary_labelled_graph_degree {E W : Type*} [Fintype E] [Fintype W] [DecidableEq W]
    (ends : E → W × W) (hLoop : ∀ e, (ends e).1 ≠ (ends e).2) (w : W) :
    (boundaryLabelledGraph ends hLoop).degree w = (quotientIncidences ends univ w).card := by
  rw [MultiGraph.degree]
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset E)
    (univ.filter (fun e : Sym2 W => w ∈ e)) (fun e => s((ends e).1,(ends e).2))
  refine h.trans ?_
  apply congrArg Finset.card
  ext e
  constructor
  · intro he
    have he' := (mem_filter.mp (mem_filter.mp he).2).2
    exact mem_filter.mpr ⟨mem_univ _,by simpa [Incident,Sym2.mem_iff,eq_comm (a := w)] using he'⟩
  · intro he
    have he' := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by
      simpa [Incident,Sym2.mem_iff,eq_comm (a := w)] using he'⟩⟩

/-- The graph's indexed copies correspond bijectively to the labels
that define it, including labels of parallel edges. -/
noncomputable def boundaryLabelledCopyEquiv {E W : Type*} [Fintype E] [DecidableEq W]
    (ends : E → W × W) (hLoop : ∀ e, (ends e).1 ≠ (ends e).2) :
    E ≃ Copies (boundaryLabelledGraph ends hLoop) :=
  (Equiv.sigmaFiberEquiv (fun e => s((ends e).1,(ends e).2))).symm.trans
    (Equiv.sigmaCongrRight (fun p => Fintype.equivFinOfCardEq (by
      exact Fintype.card_of_subtype _ (fun e => by simp))))

@[simp] theorem boundaryLabelledCopyEquiv_edge {E W : Type*} [Fintype E] [DecidableEq W]
    (ends : E → W × W) (hLoop : ∀ e, (ends e).1 ≠ (ends e).2) (e : E) :
    (boundaryLabelledCopyEquiv ends hLoop e).1 = s((ends e).1,(ends e).2) := rfl

/-- A proper palette of a regular labelled piece gives a perfect
matching in each color, using the original labels. -/
theorem boundary_labelled_perfect_palette {E W : Type*} [Fintype E] [Fintype W] [DecidableEq W]
    (ends : E → W × W) (hLoop : ∀ e, (ends e).1 ≠ (ends e).2) (k : ℕ)
    (hReg : (boundaryLabelledGraph ends hLoop).IsRegularOfDegree k)
    (hColour : Nonempty ((boundaryLabelledGraph ends hLoop).EdgeColoring k)) :
    ∃ col : E → Fin k,
      ∀ (w : W) (i : Fin k), ∃! e, Incident ends e w ∧ col e = i := by
  let G := boundaryLabelledGraph ends hLoop
  let eqv := boundaryLabelledCopyEquiv ends hLoop
  obtain ⟨C⟩ := hColour
  obtain ⟨col,hProper,_⟩ := C.exists_labelled_copy_colouring
  let color (e : E) := col (eqv e)
  have hInc (e : E) (w : W) : Incident (SimpleGraph.MultiGraph.GeneralCopies.ends G) (eqv e) w ↔ Incident ends e w := by
    rw [incident_iff]
    change w ∈ (boundaryLabelledCopyEquiv ends hLoop e).1 ↔ _
    simp [Incident,Sym2.mem_iff,eq_comm (a := w)]
  refine ⟨color,?_⟩
  intro w i
  let hits := quotientIncidences ends univ w
  let f (e : ↥hits) := color e.val
  have hInj : Function.Injective f := by
    intro e e' he
    apply Subtype.ext
    by_contra hn
    exact hProper (eqv e.val) (eqv e'.val) (fun h => hn (eqv.injective h))
      ⟨w,(hInc _ _).mpr (mem_filter.mp e.property).2,(hInc _ _).mpr (mem_filter.mp e'.property).2⟩ he
  have hCard : Fintype.card ↥hits = Fintype.card (Fin k) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (boundary_labelled_graph_degree ends hLoop w).symm.trans (hReg w)
  have hSurj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hInj,hCard⟩).2
  obtain ⟨e,he⟩ := hSurj i
  refine ⟨e.val,⟨(mem_filter.mp e.property).2,he⟩,?_⟩
  rintro e' ⟨he'W,he'I⟩
  let x : ↥hits := ⟨e',mem_filter.mpr ⟨mem_univ _,he'W⟩⟩
  exact congrArg Subtype.val (hInj (show f x = f e from he'I.trans he.symm))

end OverfullWork.ChenShan
