module

public import OverfullWork.ChenShanExteriorPaletteColours
public import OverfullWork.ChenShanPaletteJointSelection

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

/-- The finite marginal for each retained color is the number of
copies of the correction family in that color. -/
theorem exists_exterior_copy_palettes
    (p : ℕ) (C θ δ ξ : ℝ) (hC : 0 ≤ C) (hθ : 0 < θ)
    (hθOne : θ ≤ 1) (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    ∀ {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
      (M : MultiGraph V) (colour : Copies M → Fin k) (role : V → PaletteVertexRole)
      (active : Finset V) (allowed : Finset (Fin k))
      (E : Bool → Finset (Copies M)) (s : I → ℕ) (large : Bool → Prop) [DecidablePred large],
      let row (x : V) := paletteCoreRow (ends M) role univ x
      Fintype.card I ≤ p → (active.card:ℝ) ≤ C*k →
      (511/512:ℝ)*k ≤ allowed.card →
      (∑ i, s i) ≤ allowed.card → (∀ i, δ*k ≤ (s i:ℝ)) →
      (∀ v j d e, v ∈ d.1 → v ∈ e.1 → colour d = j → colour e = j → d = e) →
      (∀ x ∈ active, θ*k ≤ ((row x).card:ℝ)) →
      (∀ x ∈ active, (511/512:ℝ)*(row x).card ≤
        ((row x).filter (fun d => colour d ∈ allowed)).card) →
      (∀ b, large b → ξ*k ≤ ((E b).card:ℝ)) →
      (∀ b, large b → ∀ j ∈ allowed,
        (((E b).filter (fun d => colour d = j)).card:ℝ) ≤ ζ*k) →
      ∃ P : I → Finset (Fin k),
        (∀ i, (P i).card = s i ∧ P i ⊆ allowed) ∧
        Pairwise (fun i j => Disjoint (P i) (P j)) ∧
        (∀ i x, x ∈ active →
          let r := ((row x).filter (fun d => colour d ∈ P i)).card
          (15/16:ℝ)*((s i:ℝ)/k)*(row x).card ≤ r ∧
            (r:ℝ) ≤ 2*((s i:ℝ)/k)*(row x).card) ∧
        ∀ i b, large b →
          (((E b).filter (fun d => colour d ∈ P i)).card:ℝ) ≤
            (5/4:ℝ)*((s i:ℝ)/k)*(E b).card := by
  obtain ⟨ζ,hζ,N,hSelect⟩ :=
    exists_palettes_with_incidence_and_edge_counts p (2*p) C θ δ ξ hC hθ hθOne hδ hξ
  refine ⟨ζ,hζ,N,?_⟩
  intro k hk V I _ _ _ M colour role active allowed E s large _ row
    hI hCount hAllow hSlots hFrac hProper hActive hRemaining hLarge hWeight
  let W := ↥allowed
  let X := ↥active
  let J := I × {b // large b}
  let emb : W ↪ Fin k := Function.Embedding.subtype (· ∈ allowed)
  let A (x : X) : Finset W := ((row x).image colour).subtype (· ∈ allowed)
  let w (t : J) (j : W) : ℝ := (((E t.2.1).filter (fun d => colour d = j.1)).card:ℝ)
  have hW : Fintype.card W = allowed.card := Fintype.card_coe _
  have hMap (x : X) : (A x).map emb = (row x).image colour ∩ allowed := by
    ext j
    simp only [A,mem_map,mem_inter]
    refine ⟨fun ⟨v,hv,he⟩ => ?_,fun ⟨hj,ha⟩ => ⟨⟨j,ha⟩,Finset.mem_subtype.mpr hj,rfl⟩⟩
    change v.val = j at he
    exact ⟨he ▸ Finset.mem_subtype.mp hv,he ▸ v.property⟩
  have hCard (x : X) : (A x).card = ((row x).filter (fun d => colour d ∈ allowed)).card := by
    rw [←card_map emb,hMap,exterior_palette_row_count colour (row x) allowed
      (exterior_palette_core_row_injective M colour role x hProper)]
  have hTotal (t : J) : (∑ j, w t j) ≤ ((E t.2.1).card:ℝ) := by
    have hAll : (univ : Finset W).map emb = allowed := by
      ext j
      simp only [mem_map,mem_univ,true_and]
      exact ⟨fun ⟨v,he⟩ => (show v.val = j from he) ▸ v.property,fun hj => ⟨⟨j,hj⟩,rfl⟩⟩
    have hSum := exterior_palette_family_count colour (E t.2.1) allowed
    rw [←hAll,sum_map] at hSum
    exact hSum.le.trans (by exact_mod_cast card_filter_le _ _)
  have hJ : Fintype.card J ≤ 2*p := by
    rw [Fintype.card_prod,mul_comm]
    apply Nat.mul_le_mul _ hI
    simpa only [Fintype.card_bool] using
      (Fintype.card_le_of_injective Subtype.val (Subtype.val_injective : Function.Injective
        (Subtype.val : {b // large b} → Bool)))
  obtain ⟨T,hT,hSep,hRows,hFamilies⟩ := hSelect k hk
    (W := W) (I := I) (V := X) (J := J) hI (by rwa [show Fintype.card X = active.card from Fintype.card_coe _]) hJ
    (by rwa [hW]) (by rw [hW]; simpa only [Fintype.card_fin] using card_le_univ allowed)
    s (fun x => (row x).card) A Prod.fst w (fun t => ((E t.2.1).card:ℝ)) (by rwa [hW])
    hFrac (fun x => hActive x x.property) (fun x => (hCard x).symm ▸ hRemaining x x.property)
    (fun x => (hCard x).symm ▸ card_filter_le _ _) (fun t => hLarge _ t.2.property)
    (fun t j => ⟨Nat.cast_nonneg _,hWeight _ t.2.property j j.property⟩) hTotal
  let P (i : I) : Finset (Fin k) := (T i).map emb
  refine ⟨P,(fun i => ⟨(card_map _).trans (hT i),?_⟩),
    (fun i j hij => (disjoint_map _).mpr (hSep hij)),?_,?_⟩
  · intro j hj
    obtain ⟨v,_,rfl⟩ := mem_map.mp hj
    exact v.property
  · intro i x hx
    let : DecidableEq W := fun a b => Classical.propDecidable (a = b)
    let v : X := ⟨x,hx⟩
    have hEq : (A v ∩ T i).map emb = (row x).image colour ∩ P i := by
      ext j
      simp only [A,P,mem_map,mem_inter]
      constructor
      · rintro ⟨u,⟨hu,hT'⟩,he⟩
        change u.val = j at he
        exact ⟨he ▸ (show u.val ∈ (row x).image colour from Finset.mem_subtype.mp hu),⟨u,hT',he⟩⟩
      · rintro ⟨hj,u,hu,he⟩
        change u.val = j at he
        refine ⟨u,⟨?_,hu⟩,he⟩
        exact Finset.mem_subtype.mpr (he.symm ▸ hj)
    have hN : (A v ∩ T i).card = ((row x).filter (fun d => colour d ∈ P i)).card := by
      rw [←card_map emb,hEq,exterior_palette_row_count colour (row x) (P i)
        (exterior_palette_core_row_injective M colour role x hProper)]
    rw [←hN]
    simpa only [v] using hRows i v
  · intro i b hb
    have hSum := exterior_palette_family_count colour (E b) (P i)
    rw [show P i = (T i).map emb from rfl,sum_map] at hSum
    rw [←hSum]
    exact hFamilies (i,⟨b,hb⟩)

end OverfullWork.ChenShan
