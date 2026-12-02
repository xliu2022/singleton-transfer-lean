module

public import SingletonTransfer.Density.CherryUpper
public import SingletonTransfer.Palette.RepeatCompletion
public import SingletonTransfer.Density.DirectedHomomorphism

/-!
# The general weighted-count criterion for cherry density

The quantitative seed is an arbitrary positive function of the density
surplus. It need not originate from a directed-density threshold. The
ordered target list may contain just the prescribed orders: the complete
face family contains these orders and gives the underlying forbidden
family without discarding isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.DirectedDensity

open Palette WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]

/-- Positive weighted homomorphism counts at every surplus exclude
arbitrarily large free directed hosts, by the explicit collision bound. -/
theorem density_le_of_weighted_count_seeds (F : ∀ i, Palette 3 (C i))
    (hF : ∀ i, (F i).tuples.Nonempty) (hR : ∀ i, (F i).Rainbow) {a : ℝ}
    (hseed : ∀ s : ℝ, a < s → ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] (P : Palette 3 V) (μ : V → ℝ),
        IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ s →
          ∃ i, c ≤ (F i).homDensity P μ) :
    density F ≤ a := by
  apply density_le hF
  intro d hd
  by_contra hle
  obtain ⟨c, hc, hcount⟩ := hseed d (lt_of_not_ge hle)
  let M := ∑ i, (Fintype.card (C i)) ^ 2
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((M : ℝ) / c))
  obtain ⟨n, hn, P, _, hfree, hP⟩ := hd.2.2 N
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1 : (1 : ℝ) < n := (lt_of_le_of_lt (le_max_left _ _) hN).trans_le hNn
  have hnpos : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith only [hn1])
  obtain ⟨i, hi⟩ := hcount (Fin n) P.repeatCompletion (uniformFinWeight n)
    (isProbabilityWeight_uniformFinWeight hnpos) (hP.repeatCompletion hnpos hd.2.1)
  have hupper := homDensity_repeatCompletion_le_of_free (F i) (hR i) P (hfree i) hnpos
  have hM : (Fintype.card (C i) : ℝ) ^ 2 ≤ M := by
    exact_mod_cast (Finset.single_le_sum (f := fun j => (Fintype.card (C j)) ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have htail : (M : ℝ) / n < c := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hnpos)).mpr
    have hlarge : (M : ℝ) / c < n :=
      (lt_of_le_of_lt (le_max_right _ _) hN).trans_le hNn
    have h := (div_lt_iff₀ hc).mp hlarge
    simpa only [mul_comm] using h
  have hh := hupper.trans (div_le_div_of_nonneg_right hM (Nat.cast_nonneg n))
  exact (not_lt_of_ge (hi.trans hh)) htail

end SingletonTransfer.DirectedDensity

namespace SingletonTransfer.CherryDensity

universe u v

variable {ι : Type u} [Fintype ι] {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, LinearOrder (C i)]

/-- Manuscript Lemma 6.4, for every finite list of ordered targets and
an arbitrary real bound. The hypothesis supplies only its own seeds. -/
theorem density_le_of_ordered_palette_count_seeds (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {a : ℝ}
    (hseed : ∀ s : ℝ, a < s → ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] (P : Palette 3 V) (μ : V → ℝ),
        Palette.IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ s →
          ∃ i, c ≤ (F i).facePalette.homDensity P μ) :
    density F ≤ a := by
  rw [density_eq_directed_face_density F hF]
  apply le_trans (b := DirectedDensity.density (fun i => (F i).facePalette))
  · apply DirectedDensity.density_le_of_homs (fun i => (F i).facePalette)
      (Palette.FaceFamily.palette F)
      (fun i => KGraph.facePalette_tuples_nonempty (hF i))
      (fun i => KGraph.facePalette_rainbow (F i))
      (Palette.FaceFamily.palette_tuples_nonempty F hF)
    intro i
    exact Palette.FaceFamily.exists_index_of_colouring F i (Palette.Hom.refl _)
  · exact DirectedDensity.density_le_of_weighted_count_seeds
      (fun i => (F i).facePalette) (fun i => KGraph.facePalette_tuples_nonempty (hF i))
      (fun i => KGraph.facePalette_rainbow (F i)) hseed

end SingletonTransfer.CherryDensity


namespace SingletonTransfer.CherryDensity

open Palette WeightedKernel
open scoped BigOperators

universe u v w

variable {ι : Type u} [Fintype ι] {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The positive sum formulation of Lemma 6.6. Every full vertex ordering
is included; unused face colours integrate to one. -/
theorem exists_weighted_face_sum (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd : density F < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type w) [Fintype V] (P : Palette 3 V) (μ : V → ℝ),
      IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ d →
        c ≤ ∑ j : FaceFamily.Index F, (FaceFamily.palette F j).homDensity P μ := by
  obtain ⟨c, hc, hcount⟩ := exists_weighted_face_count F hF hd
  refine ⟨c, hc, ?_⟩
  intro V inst P μ hμ hP
  obtain ⟨j, hj⟩ := hcount V P μ hμ hP
  exact hj.trans (Finset.single_le_sum (fun i _ => homDensity_nonneg _ _ hμ.1) (Finset.mem_univ j))

end SingletonTransfer.CherryDensity
