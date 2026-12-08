module

public import SingletonTransfer.Structure.CancellativeStabilityColors
public import SingletonTransfer.Structure.FiniteVertexDeletion

/-!
# Constructing the color frame from an actual link-union triangle

The reference configuration used in the finite color argument is obtained
from any actual triangle of the union graph. Anchor colors are extracted
from actual hyperedges and their injectivity follows from cancellation.
References may lie in a retained vertex set without any requirement that
the original three anchor vertices survived graph pruning.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} [DecidableEq V]

theorem tripleLink_card_eq_vertexDegree [Fintype V] (H : KGraph 3 V) (x : V) :
    (H.tripleLink x).edgeFinset.card = H.vertexDegree x :=
  H.tripleLink_card_eq_incident_card x

theorem Cancellative.tripleLinkUnion_cliqueFree_four_of_vertexDegree [Fintype V]
    {H : KGraph 3 V} (hH : H.Cancellative) (e : Finset V) (he : e ∈ H.edges)
    (hdeg : ∀ x : V, (Fintype.card V : ℝ) ^ 2 / 14 < (H.vertexDegree x : ℝ)) :
    (H.tripleLinkUnion e).CliqueFree 4 := by
  apply hH.tripleLinkUnion_cliqueFree_four e he
  simpa only [tripleLink_card_eq_vertexDegree] using hdeg

/-- Every actual reference triangle supplies the three anchor colors. -/
theorem Cancellative.exists_colorFrame {H : KGraph 3 V} (hH : H.Cancellative)
    (e : Finset V) (he : e ∈ H.edges) (b : Fin 3 ↪ V)
    (hb : ∀ i : Fin 3, (H.tripleLinkUnion e).Adj (b (nextTripleColor i))
      (b (prevTripleColor i))) :
    ∃ F : CancellativeColorFrame H, tupleEdge F.anchor = e ∧ F.reference = b := by
  let c : Fin 3 → V := fun i => Classical.choose (hb i)
  have hc (i : Fin 3) : c i ∈ e ∧
      (H.tripleLink (c i)).Adj (b (nextTripleColor i)) (b (prevTripleColor i)) :=
    Classical.choose_spec (hb i)
  have h0 : (H.tripleLink (c 0)).Adj (b 1) (b 2) := by
    simpa [nextTripleColor, prevTripleColor] using (hc 0).2
  have h1 : (H.tripleLink (c 1)).Adj (b 2) (b 0) := by
    simpa [nextTripleColor, prevTripleColor] using (hc 1).2
  have h2 : (H.tripleLink (c 2)).Adj (b 0) (b 1) := by
    simpa [nextTripleColor, prevTripleColor] using (hc 2).2
  have hb0 : (H.tripleLinkUnion e).Adj (b 1) (b 2) := by
    simpa [nextTripleColor, prevTripleColor] using hb 0
  have hb1 : (H.tripleLinkUnion e).Adj (b 2) (b 0) := by
    simpa [nextTripleColor, prevTripleColor] using hb 1
  have hb2 : (H.tripleLinkUnion e).Adj (b 0) (b 1) := by
    simpa [nextTripleColor, prevTripleColor] using hb 2
  have h01 : c 0 ≠ c 1 := hH.tripleLink_triangle_colors_ne e h0.symm h1 hb2.symm
  have h02 : c 0 ≠ c 2 := hH.tripleLink_triangle_colors_ne e h0 h2.symm hb1
  have h12 : c 1 ≠ c 2 := hH.tripleLink_triangle_colors_ne e h1.symm h2 hb0.symm
  have hinj : Function.Injective c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hsub : tupleEdge c ⊆ e := by
    intro x hx
    obtain ⟨i, rfl⟩ := mem_tupleEdge.mp hx
    exact (hc i).1
  have heq : tupleEdge c = e := Finset.eq_of_subset_of_card_le hsub (by
    rw [tupleEdge_card c hinj, H.uniform e he])
  let F : CancellativeColorFrame H :=
    { anchor := ⟨c, hinj⟩
      reference := b
      anchorEdge := heq.symm ▸ he
      referenceColor := fun i => (hc i).2 }
  exact ⟨F, heq, rfl⟩

/-- The vertex-set form avoids making any independent representation assumption. -/
theorem Cancellative.exists_colorFrame_of_triangle {H : KGraph 3 V}
    (hH : H.Cancellative) (e : Finset V) (he : e ∈ H.edges) {x y z : V}
    (hxy : (H.tripleLinkUnion e).Adj x y)
    (hxz : (H.tripleLinkUnion e).Adj x z)
    (hyz : (H.tripleLinkUnion e).Adj y z) :
    ∃ F : CancellativeColorFrame H, F.graph = H.tripleLinkUnion e ∧
      F.reference 0 = x ∧ F.reference 1 = y ∧ F.reference 2 = z := by
  let b : Fin 3 ↪ V :=
    ⟨![x, y, z], by
      intro i j hij
      have hnxy := hxy.ne
      have hnxz := hxz.ne
      have hnyz := hyz.ne
      fin_cases i <;> fin_cases j <;> simp_all⟩
  have hb (i : Fin 3) : (H.tripleLinkUnion e).Adj (b (nextTripleColor i))
      (b (prevTripleColor i)) := by
    fin_cases i
    · exact hyz
    · exact hxz.symm
    · exact hxy
  obtain ⟨F, hFa, hFb⟩ := hH.exists_colorFrame e he b hb
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · simp only [CancellativeColorFrame.graph, hFa]
  · rw [hFb]; rfl
  · rw [hFb]; rfl
  · rw [hFb]; rfl

/-- Actual references can be chosen in an arbitrary retained set containing a triangle. -/
theorem Cancellative.exists_colorFrame_in {H : KGraph 3 V} (hH : H.Cancellative)
    (e : Finset V) (he : e ∈ H.edges) (R : Finset V)
    (htriangle : ∃ x ∈ R, ∃ y ∈ R, ∃ z ∈ R,
      (H.tripleLinkUnion e).Adj x y ∧ (H.tripleLinkUnion e).Adj x z ∧
      (H.tripleLinkUnion e).Adj y z) :
    ∃ F : CancellativeColorFrame H, F.graph = H.tripleLinkUnion e ∧
      ∀ i : Fin 3, F.reference i ∈ R := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := htriangle
  obtain ⟨F, hF, hFx, hFy, hFz⟩ := hH.exists_colorFrame_of_triangle e he hxy hxz hyz
  refine ⟨F, hF, ?_⟩
  intro i
  fin_cases i
  · change F.reference (0 : Fin 3) ∈ R
    rw [hFx]
    exact hx
  · change F.reference (1 : Fin 3) ∈ R
    rw [hFy]
    exact hy
  · change F.reference (2 : Fin 3) ∈ R
    rw [hFz]
    exact hz

end SingletonTransfer.KGraph
