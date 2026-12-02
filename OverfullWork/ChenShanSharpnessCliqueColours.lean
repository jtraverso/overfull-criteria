module

public import OverfullWork.ChenShanSharpnessOddCuts
public import OverfullWork.ChenShanSharpnessColourSaturation

@[expose] public section

namespace OverfullWork.ChenShan.PetersenSharpness

open Finset SimpleGraph MultiGraph
open scoped Classical

def cliqueVertices {k : ℕ} (i : Fin 4) : Finset (SharpnessVertex k) :=
  univ.map ⟨fun v => Sum.inl (i,v),fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

@[simp] theorem mem_cliqueVertices {k : ℕ} (i j : Fin 4) (v : Fin k) :
    Sum.inl (j,v) ∈ cliqueVertices i ↔ j = i := by
  constructor
  · intro h
    obtain ⟨t,_,he⟩ := mem_map.mp h
    exact (congrArg Prod.fst (Sum.inl.inj he)).symm
  · rintro rfl
    exact mem_map.mpr ⟨v,mem_univ _,rfl⟩

private theorem cliqueVertices_card (k : ℕ) (i : Fin 4) :
    (cliqueVertices (k := k) i).card = k := by simp [cliqueVertices]

/-- Each color of a putative (k)-edge coloring misses one vertex
inside each (K_k). This identifies the only possible attachment
point for an external occurrence of that color. -/
theorem sharpness_clique_colour_missing_one {k : ℕ} (hOdd : Odd k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) (i : Fin 4) :
    ∀ c : Fin k, ((C.restrictColouring (cliqueVertices i)).missingSet (cliqueVertices i) c).card = 1 := by
  let S : Finset (SharpnessVertex k) := cliqueVertices i
  let G := sharpnessGraph k
  let M := (ofSimpleGraph G).restrict S
  have hS : S.card = k := cliqueVertices_card k i
  have hSupport (v : SharpnessVertex k) (hv : v ∉ S) : M.degree v = 0 := by
    rw [degree_restrict,ite_eq_right hv]
  have hInside (v : SharpnessVertex k) (hv : v ∈ S) : M.degree v = k-1 := by
    obtain ⟨u,_,he⟩ := mem_map.mp hv
    have hsub : (Sum.inl (i,u) : SharpnessVertex k) = v := he
    subst v
    change (Sum.inl (i,u) : SharpnessVertex k) ∈ S at hv
    change M.degree (.inl (i,u)) = k-1
    have hAdj (w : SharpnessVertex k) (hw : w ∈ S) :
        G.Adj (.inl (i,u)) w ↔ w ≠ .inl (i,u) := by
      obtain ⟨t,_,rfl⟩ := mem_map.mp hw
      change sharpnessAdj (.inl (i,u)) (.inl (i,t)) ↔ Sum.inl (i,t) ≠ Sum.inl (i,u)
      simp [sharpnessAdj,forwardLink,ne_comm]
    rw [degree_restrict,ite_eq_left hv]
    simp only [ofSimpleGraph,mem_edgeSet]
    rw [← card_filter]
    have hFilter : S.filter (fun w => G.Adj (.inl (i,u)) w) = S.erase (.inl (i,u)) := by
      ext w
      rw [mem_filter,mem_erase]
      exact ⟨fun h => ⟨(hAdj w h.1).mp h.2,h.1⟩,fun h => ⟨h.2,(hAdj w h.2).mpr h.1⟩⟩
    rw [hFilter,card_erase_of_mem hv,hS]
  have hSum : ∑ v : SharpnessVertex k, M.degree v = k*(k-1) := by
    rw [← sum_subset (subset_univ S) (fun v _ hv => hSupport v hv)]
    simp only [sum_congr rfl hInside,sum_const,Nat.nsmul_eq_mul,hS]
  have hTwice := M.sum_degrees_eq_twice_edgeCount
  rw [hSum] at hTwice
  have hSize : M.edgeCount = k*(S.card/2) := by
    obtain ⟨r,hr⟩ := hOdd
    have hHalf : S.card/2 = r := by omega
    have hSplit : k*(k-1) = 2*(k*r) := by
      rw [show k-1 = 2*r by omega]
      ring
    rw [hHalf]
    omega
  exact each_colour_misses_one_of_odd_capacity (C.restrictColouring S) S (hS.symm ▸ hOdd) hSupport hSize

/-- At the size of Proposition 6.1, every color leaves a unique
unmatched vertex in the entire graph. -/
theorem sharpness_graph_colour_missing_one {k : ℕ} (hk : 3 ≤ k)
    (C : (ofSimpleGraph (sharpnessGraph k)).EdgeColoring k) :
    ∀ c : Fin k, (C.missingSet univ c).card = 1 := by
  apply each_colour_misses_one_of_odd_capacity C univ
  · rw [card_univ,sharpnessGraph_order]
    exact ⟨2*k+2,by omega⟩
  · exact fun v h => (h (mem_univ v)).elim
  · rw [edgeCount_ofSimpleGraph,sharpnessGraph_size hk,card_univ,sharpnessGraph_order]
    have hHalf : (4*k+5)/2 = 2*k+2 := by omega
    rw [hHalf]
    ring

end OverfullWork.ChenShan.PetersenSharpness
