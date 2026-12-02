module

public import SingletonTransfer.Palette.CoreAxisCrossThresholds
public import SingletonTransfer.Palette.CoreAxisDataLift
public import SingletonTransfer.Weighted.FewRegularLabels
public import SingletonTransfer.Weighted.ThresholdRootLabel

/-! # Actual core partitions from selected clones with few regular candidates -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {m T : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.exists_core_partition_of_few_candidates (hχ : Admissible P F χ)
    {r ε s ell δ : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (hs : 0 < s) (hell : 0 ≤ ell) (hcross : 36 * r ^ 2 < s * s)
    (hbudget : (m : ℝ) * ε + 4 * ε ^ 2 / s + 4 * ε ^ 2 / s < s ^ m)
    (j : I) (L : Finset R)
    {W : Type*} [DecidableEq W] (Q : KGraph (m + 2) W)
    (f : KGraph.Embedding Q (P j).core)
    (hfew : ∀ v, (L.filter (fun l => ell < rootMass χ j l (Sum.inl (f v)))).card ≤ 1)
    (hsum : ((Lᶜ).card : ℝ) * s + s + (Fintype.card R : ℝ) * ell ≤ δ)
    {ν : ∀ i, (Fin T → A i) → ℝ}
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (hsupp : ∀ i t, ν i t ≠ 0 → t ∈ (P i).aux.cliqueTuples T)
    (hmarg : ∀ i d x, (∑ t, if t d = x then ν i t else 0) = uniformWeight (A i) x)
    (hT : ∀ a, Fintype.card (V a) ≤ T)
    (hδ : ∀ a, (Fintype.card (V a) : ℝ) * δ < 1) :
    Nonempty (KGraph.JoinPartition F Q R) := by
  classical
  let color (v : W) := thresholdRootLabel (fun l => rootMass χ j l (Sum.inl (f v))) s
  refine ⟨⟨color, ?_, ?_⟩⟩
  · intro l E hE hcolor
    let u := KGraph.enumerate E (Q.uniform E hE)
    have hu : KGraph.tupleEdge u = E := KGraph.tupleEdge_enumerate E (Q.uniform E hE)
    have hmass (d : Fin (m + 2)) : s ≤ rootMass χ j l (Sum.inl (f (u d))) := by
      have humem : u d ∈ E := hu ▸ KGraph.mem_tupleEdge.mpr ⟨d, rfl⟩
      exact (thresholdRootLabel_some (hcolor (u d) humem)).le
    let p₀ : FacePalette.Profile (C j) := fun J => Classical.choice inferInstance
    have hedge : KGraph.tupleEdge (fun d => Sum.inl (f (u d))) ∈ ((P j).profileGraph p₀).edges := by
      have he := ((P j).coreEmbedding p₀).map_edge _ (f.map_edge E hE)
      change (E.image f).image Sum.inl ∈ ((P j).profileGraph p₀).edges at he
      simpa only [← hu, KGraph.tupleEdge, image_image, Function.comp_def] using he
    exact hχ.root_sections_forbid_of_bounds hr hr3 hε hP hm herr hs.le hs hs
      hcross hbudget j l (fun d => Sum.inl (f (u d))) (hmass 0) (hmass 1)
      (fun d => hmass d.succ.succ) p₀ hedge
  · intro a g
    by_contra! hn
    apply hχ.not_all_core_root_sums_small j a (f.comp g) hν hsupp hmarg (hT a) (hδ a)
    intro v
    apply (sum_le_of_one_large_regular_label
      (fun l => rootMass χ j l (Sum.inl (f (g v)))) L hs.le hell ?_ (hfew (g v))).trans hsum
    intro l
    exact thresholdRootLabel_none (hn v) l

end SingletonTransfer.CoreAxis
