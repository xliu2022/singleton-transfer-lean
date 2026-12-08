module

public import SingletonTransfer.Structure.HomProfiles
public import SingletonTransfer.Structure.EditDistance
public import SingletonTransfer.Palette.RandomHom
public import SingletonTransfer.Weighted.SetSections

/-!
# Vanishing edits preserve all homomorphism densities

An actual homomorphism can change status only if at least one source edge
lands in an edited tuple.  The finite union bound gives a uniform Lipschitz
constant (the number of ordered source edges).  Relabelling the host and
minimizing over all relabellings gives the same bound for edit distance.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open WeightedKernel
open scoped BigOperators symmDiff

attribute [local instance] Classical.propDecidable

universe u v
variable {k : ℕ} {I : Type u} {V : Type v} [Fintype I] [Fintype V]
  [DecidableEq I] [DecidableEq V]

theorem homDensity_le_add_tuple_edits (A : Palette k I) (hA : A.Rainbow)
    (P Q : Palette k V) {μ : V → ℝ} (hμ : IsProbabilityWeight μ) :
    homDensity A P μ ≤ homDensity A Q μ + (A.tuples.card : ℝ) *
      weightedValue (⟨P.tuples ∆ Q.tuples⟩ : Palette k V) μ := by
  let Bad (t : A.tuples) : Finset (I → V) :=
    Finset.univ.filter (fun f => f ∘ t.val ∈ P.tuples ∆ Q.tuples)
  let bad := Finset.univ.biUnion Bad
  have hsub : homFunctions A P ⊆ homFunctions A Q ∪ bad := by
    intro f hf
    by_cases hQ : f ∈ homFunctions A Q
    · exact Finset.mem_union_left _ hQ
    · have hfail : ∃ t ∈ A.tuples, f ∘ t ∉ Q.tuples := by
        by_contra! h
        exact hQ (mem_homFunctions.mpr h)
      obtain ⟨t, ht, hbad⟩ := hfail
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_symmDiff.mpr (Or.inl ⟨mem_homFunctions.mp hf t ht, hbad⟩)⟩⟩
  have hnonneg := (isProbabilityWeight_pi (fun _ : I => hμ)).1
  have hsplit := (mass_mono hnonneg hsub).trans
    (mass_union_le hnonneg (homFunctions A Q) bad)
  have hbad : mass (piWeight (fun _ : I => μ)) bad ≤
      (A.tuples.card : ℝ) * weightedValue (⟨P.tuples ∆ Q.tuples⟩ : Palette k V) μ := by
    calc
      _ ≤ ∑ t : A.tuples, mass (piWeight (fun _ : I => μ)) (Bad t) :=
        mass_biUnion_le hnonneg Finset.univ Bad
      _ = ∑ _t : A.tuples, weightedValue (⟨P.tuples ∆ Q.tuples⟩ : Palette k V) μ := by
        apply Finset.sum_congr rfl
        intro t _
        simpa only [Bad, mass, Finset.sum_filter, piWeight] using
          sum_allowed_restriction_weight (⟨P.tuples ∆ Q.tuples⟩ : Palette k V)
            hμ t.val (hA t.val t.property)
      _ = _ := by simp
  change homDensity A P μ ≤ homDensity A Q μ + mass (piWeight (fun _ : I => μ)) bad at hsplit
  linarith only [hsplit, hbad]

theorem abs_homDensity_sub_le_tuple_edits (A : Palette k I) (hA : A.Rainbow)
    (P Q : Palette k V) {μ : V → ℝ} (hμ : IsProbabilityWeight μ) :
    |homDensity A P μ - homDensity A Q μ| ≤ (A.tuples.card : ℝ) *
      weightedValue (⟨P.tuples ∆ Q.tuples⟩ : Palette k V) μ := by
  have h₁ := homDensity_le_add_tuple_edits A hA P Q hμ
  have h₂ := homDensity_le_add_tuple_edits A hA Q P hμ
  rw [symmDiff_comm Q.tuples P.tuples] at h₂
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end SingletonTransfer.Palette

namespace SingletonTransfer.KGraph

open scoped symmDiff

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

def editDifferenceGraph (G H : KGraph k V) : KGraph k V where
  edges := G.edges ∆ H.edges
  uniform := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨hG, _⟩ | ⟨hH, _⟩
    · exact G.uniform e hG
    · exact H.uniform e hH

theorem toPalette_editDifferenceGraph (G H : KGraph k V) :
    (editDifferenceGraph G H).toPalette =
      (⟨G.toPalette.tuples ∆ H.toPalette.tuples⟩ : Palette k V) := by
  apply congrArg Palette.mk
  ext t
  simp only [mem_toPalette, editDifferenceGraph, Finset.mem_symmDiff,
    Finset.mem_filter, Finset.mem_univ, true_and]

theorem uniformValue_editDifferenceGraph (G H : KGraph k V) :
    (editDifferenceGraph G H).uniformValue = labeledEditDistance G H := by
  rw [uniformValue_eq]
  unfold editDifferenceGraph labeledEditDistance editScale edgeDisagreement
  ring

end SingletonTransfer.KGraph

namespace SingletonTransfer.Structure

open KGraph Palette Filter WeightedKernel
open scoped Topology symmDiff

attribute [local instance] Classical.propDecidable

variable {k n : ℕ}

theorem finiteHomDensity_relabel (A : FiniteGraph k) (G : KGraph k (Fin n))
    (e : Equiv.Perm (Fin n)) : finiteHomDensity A (G.relabel e) = finiteHomDensity A G := by
  have hc : (homFunctions A.2.toPalette (G.relabel e).toPalette).card =
      (homFunctions A.2.toPalette G.toPalette).card := by
    symm
    apply Finset.card_bij (fun f _ => e ∘ f)
    · intro f hf
      let φ : KGraph.Hom A.2 G := KGraph.Hom.ofPalette ⟨f, mem_homFunctions.mp hf⟩
      exact mem_homFunctions.mpr
        (((G.relabelEmbedding e).toHom.comp φ).toPalette.map_tuple)
    · intro f _ g _ h
      funext x
      exact e.injective (congrFun h x)
    · intro g hg
      let φ : KGraph.Hom A.2 (G.relabel e) :=
        KGraph.Hom.ofPalette ⟨g, mem_homFunctions.mp hg⟩
      refine ⟨e.symm ∘ g, ?_, ?_⟩
      · exact mem_homFunctions.mpr
          (((G.relabelInverseEmbedding e).toHom.comp φ).toPalette.map_tuple)
      · funext x
        exact e.apply_symm_apply (g x)
  simp only [finiteHomDensity, homDensity_uniformFin, hc]

theorem abs_finiteHomDensity_sub_le_labeled (A : FiniteGraph k)
    (G H : KGraph k (Fin n)) (hn : 0 < n) :
    |finiteHomDensity A G - finiteHomDensity A H| ≤
      (A.2.toPalette.tuples.card : ℝ) * labeledEditDistance G H := by
  have h := abs_homDensity_sub_le_tuple_edits A.2.toPalette A.2.toPalette_rainbow
    G.toPalette H.toPalette (isProbabilityWeight_uniformFinWeight hn)
  rw [← toPalette_editDifferenceGraph] at h
  have he : weightedValue (editDifferenceGraph G H).toPalette (uniformFinWeight n) =
      labeledEditDistance G H := by
    rw [← uniformValue_editDifferenceGraph]
    simp only [uniformValue, Fintype.card_fin]
    rfl
  simpa only [finiteHomDensity, he] using h

theorem abs_finiteHomDensity_sub_le_editDistance (A : FiniteGraph k)
    (G H : KGraph k (Fin n)) (hn : 0 < n) :
    |finiteHomDensity A G - finiteHomDensity A H| ≤
      (A.2.toPalette.tuples.card : ℝ) * editDistance G H := by
  obtain ⟨e, he⟩ := exists_optimal_editDistance G H
  simpa only [finiteHomDensity_relabel, he] using
    abs_finiteHomDensity_sub_le_labeled A G (H.relabel e) hn

/-- A vanishing normalized edit distance preserves every finite homomorphism limit. -/
theorem tendsto_finiteHomDensity_of_editDistance (A : FiniteGraph k)
    (n : ℕ → ℕ) (G H : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun j => editDistance (G j) (H j)) atTop (nhds 0))
    {a : ℝ} (hG : Tendsto (fun j => finiteHomDensity A (G j)) atTop (nhds a)) :
    Tendsto (fun j => finiteHomDensity A (H j)) atTop (nhds a) := by
  have hb : ∀ᶠ j in atTop,
      |finiteHomDensity A (G j) - finiteHomDensity A (H j)| ≤
        (A.2.toPalette.tuples.card : ℝ) * editDistance (G j) (H j) := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    exact abs_finiteHomDensity_sub_le_editDistance A (G j) (H j) (by omega)
  have ha : Tendsto (fun j => |finiteHomDensity A (G j) - finiteHomDensity A (H j)|)
      atTop (nhds 0) := squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    hb (by simpa only [mul_zero] using hd.const_mul (A.2.toPalette.tuples.card : ℝ))
  have hsub : Tendsto (fun j => finiteHomDensity A (G j) - finiteHomDensity A (H j))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using ha
  simpa only [sub_sub_cancel, sub_zero] using hG.sub hsub

end SingletonTransfer.Structure
