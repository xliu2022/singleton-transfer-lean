module

public import SingletonTransfer.Structure.TemplateExtremalProfiles

/-!
# Free extremal finite templates have actual free realizations at every order

Strictly positive template weights make every allowed source-to-class map
contribute positive homomorphism density. Thus kernel freeness excludes all
homomorphisms into every finite realization, including repeated class labels.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon Palette WeightedKernel Filter
open scoped Topology BigOperators

attribute [local instance] Classical.propDecidable

universe u v w
variable {k n : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

namespace FiniteWeightedTemplate

def realizePaletteProjection (T : FiniteWeightedTemplate k)
    (label : Fin n → Fin T.classCount) : Palette.Hom (T.realize label).toPalette T.palette where
  toFun := label
  map_tuple := by
    intro t ht
    rw [T.realize_toPalette] at ht
    exact Palette.mem_clone.mp (mem_rainbowPart.mp ht).1

theorem kernel_homDensity_pos_of_paletteHom (T : FiniteWeightedTemplate k)
    (A : KGraph k V) (f : Palette.Hom A.toPalette T.palette) :
    0 < T.kernel.homDensity T.measure A := by
  rw [T.kernel_homDensity]
  unfold Palette.homDensity mass
  apply Finset.sum_pos'
  · intro g _
    exact Finset.prod_nonneg (fun i _ => (T.positive (g i)).le)
  · exact ⟨f, mem_homFunctions.mpr f.map_tuple,
      Finset.prod_pos (fun i _ => T.positive (f i))⟩

/-- Every actual realization of a kernel-free positive-weight template is
homomorphism-free for the same graph. -/
theorem realize_homFree_of_kernel_homDensity_zero (T : FiniteWeightedTemplate k)
    (A : KGraph k V) (hzero : T.kernel.homDensity T.measure A = 0)
    (label : Fin n → Fin T.classCount) : (T.realize label).HomFree A := by
  rintro ⟨f⟩
  have h := T.kernel_homDensity_pos_of_paletteHom A
    ((T.realizePaletteProjection label).comp f.toPalette)
  rw [hzero] at h
  exact (lt_irrefl 0) h

variable {ι : Type v} {C : ι → Type w}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

omit [Fintype V] [DecidableEq V] in
theorem realization_homFreeFamily_of_kernel_free
    (T : FiniteWeightedTemplate k) (F : ∀ i, KGraph k (C i))
    (hfree : ∀ i, T.kernel.homDensity T.measure (F i) = 0) (n : ℕ) :
    HomFreeFamily F (T.realization n) :=
  fun i => T.realize_homFree_of_kernel_homDensity_zero (F i) (hfree i) (T.canonicalLabel n)

omit [Fintype V] [DecidableEq V] in
/-- The canonical realizations are an actual hom-free near-extremal sequence
at all integer orders, not just along a selected subsequence. -/
theorem realizations_nearExtremal_of_kernel_extremal
    (T : FiniteWeightedTemplate k) (F : ∀ i, KGraph k (C i))
    (hfree : ∀ i, T.kernel.homDensity T.measure (F i) = 0)
    (hext : T.kernel.edgeDensity T.measure = OrdinaryDensity.density F) :
    NearExtremal F id T.realization := by
  refine ⟨tendsto_id, fun n => (T.realization_homFreeFamily_of_kernel_free F hfree n).free, ?_⟩
  have h := T.tendsto_finiteHomDensity_realization (edgeTest k)
  simp only [finiteHomDensity_edgeTest] at h
  have he : (T.profile (edgeTest k) : ℝ) = OrdinaryDensity.density F :=
    (T.kernel_homDensity_profile (edgeTest k)).symm.trans
      ((T.kernel.homDensity_edgeGraph T.measure).trans hext)
  rwa [he] at h

end FiniteWeightedTemplate

variable {ι : Type v} {C : ι → Type w}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

omit [Fintype V] [DecidableEq V] in
/-- Being actually approached already guarantees genuine free canonical
realizations at every order and the required extremal density limit. -/
theorem ApproachedTemplate.realizations_nearExtremal
    {F : ∀ i, KGraph k (C i)} {T : FiniteWeightedTemplate k}
    (hT : ApproachedTemplate F T) : NearExtremal F id T.realization := by
  obtain ⟨hfree, hext⟩ := hT.kernel_extremal
  exact T.realizations_nearExtremal_of_kernel_extremal F hfree hext

end SingletonTransfer.Structure
