module

public import OverfullWork.ChenShanExteriorCopyPartition

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

/-- A family of (k) perfect matchings in a (k)-regular multigraph
only needs an injection into the original copies. Regularity forces
the injection to exhaust them. -/
theorem factorization_of_copy_injection {V K : Type*} [Fintype V] [Fintype K]
    {E : K → Type*}
    (M : MultiGraph V) (k : ℕ) (hReg : ∀ v, M.degree v = k) (colourIndex : K ≃ Fin k)
    (endsIn : ∀ i, E i → V × V) (embed : (Σ i, E i) ↪ Copies M)
    (hEdge : ∀ i e, s((endsIn i e).1,(endsIn i e).2) = (embed ⟨i,e⟩).1)
    (hPerfect : ∀ i v, ∃! e, (endsIn i e).1 = v ∨ (endsIn i e).2 = v) :
    ∃ C : M.EdgeColoring k, C.IsFactorization := by
  have hBij : Function.Bijective embed := by
    refine ⟨embed.injective,?_⟩
    intro c
    let v := (ends M c).1
    let S := univ.filter (fun a : Copies M => (ends M a).1 = v ∨ (ends M a).2 = v)
    have hSize : S.card = k := (degree_eq M v).trans (hReg v)
    let take (i : K) := (hPerfect i v).choose
    have hTouch (i : K) : (endsIn i (take i)).1 = v ∨ (endsIn i (take i)).2 = v :=
      (hPerfect i v).choose_spec.1
    let f (i : K) : ↥S := ⟨embed ⟨i,take i⟩,mem_filter.mpr ⟨mem_univ _,by
      apply (incident_iff M _ v).mpr
      rw [← hEdge]
      exact Sym2.mem_iff.mpr ((hTouch i).imp Eq.symm Eq.symm)⟩⟩
    have hf : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h =>
        congrArg Sigma.fst (embed.injective (congrArg Subtype.val h)),by
          rw [Fintype.card_congr colourIndex,Fintype.card_fin,Fintype.card_coe,hSize]⟩
    have hc : c ∈ S := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
    obtain ⟨i,hi⟩ := hf.2 ⟨c,hc⟩
    exact ⟨⟨i,take i⟩,congrArg Subtype.val hi⟩
  let split := (Equiv.ofBijective embed hBij).symm
  have hSplit (c : Copies M) : embed (split c) = c := (Equiv.ofBijective embed hBij).apply_symm_apply c
  let colour (c : Copies M) := colourIndex (split c).1
  have hProper : ShannonColouring.IsProperEdgeColouring (ends M) colour := by
    intro c d hne hAdj hSame
    obtain ⟨v,hc,hd⟩ := hAdj
    have hInc (a : Copies M) (ha : ShannonColouring.Incident (ends M) a v) :
        (endsIn (split a).1 (split a).2).1 = v ∨ (endsIn (split a).1 (split a).2).2 = v := by
      have hv := (incident_iff M a v).mp ha
      have h := (hEdge (split a).1 (split a).2).trans (congrArg Sigma.fst (hSplit a))
      rw [← h] at hv
      exact (Sym2.mem_iff.mp hv).imp Eq.symm Eq.symm
    have he : (split c).1 = (split d).1 := colourIndex.injective hSame
    have hc' := hInc c hc
    have hd' := hInc d hd
    apply hne
    apply split.injective
    generalize hC : split c = a at *
    generalize hD : split d = b at *
    rcases a with ⟨i,e⟩
    rcases b with ⟨j,f⟩
    cases he
    obtain ⟨z,_,hz⟩ := hPerfect i v
    exact congrArg (Sigma.mk i) ((hz e hc').trans (hz f hd').symm)
  let C := edgeColoring M colour hProper
  exact ⟨C,C.isFactorization_of_regular hReg⟩

end OverfullWork.ChenShan
