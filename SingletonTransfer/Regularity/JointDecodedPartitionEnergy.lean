module

public import SingletonTransfer.Regularity.InjectedPartitionEnergy

/-!
# One joint decoder controls both the partition and the source

Encode the old partition label and source colour in one actual source.
Its decoded projections supply the old-label decoder and the new source.
Every error in either projection is a genuine error of that same joint
source. The energy capacity still depends only on the original colours.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {X : Type u} {Y : Type v} {A : Type w} {B : Type z} {C : Type t}

/-- Postcomposing actual labels cannot create an error at an unchanged point. -/
theorem changedLabels_postcomp_subset [Fintype Y]
    (f g : Y → A) (r : A → B) :
    changedLabels (r ∘ f) (r ∘ g) ⊆ changedLabels f g := by
  intro y hy
  simp only [mem_changedLabels, Function.comp_apply] at hy ⊢
  exact fun h => hy (congrArg r h)

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C] [DecidableEq X]

/-- A single decoded joint source supplies both terms of the common-host
energy comparison. The outside partition and source are retained exactly. -/
theorem partitionColourEnergy_patch_joint_le {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (ι : Y ↪ X) (p : X → A) (q : Y → B)
    (decode : B → A × C) (f : X → C) :
    partitionColourEnergy μ p f ≤
      partitionColourEnergy μ (patchPartition ι p q)
        (Function.extend ι (fun y => (decode (q y)).2) f) +
      (2 * Fintype.card C + 4) * mass μ
        ((changedLabels (fun y => (p (ι y), f (ι y))) (decode ∘ q)).image ι) := by
  have hp : changedLabels (p ∘ ι) ((Prod.fst ∘ decode) ∘ q) ⊆
      changedLabels (fun y => (p (ι y), f (ι y))) (decode ∘ q) := by
    simpa only [Function.comp_def] using changedLabels_postcomp_subset
      (fun y => (p (ι y), f (ι y))) (decode ∘ q) Prod.fst
  have hs : changedLabels (f ∘ ι) (fun y => (decode (q y)).2) ⊆
      changedLabels (fun y => (p (ι y), f (ι y))) (decode ∘ q) := by
    simpa only [Function.comp_def] using changedLabels_postcomp_subset
      (fun y => (p (ι y), f (ι y))) (decode ∘ q) Prod.snd
  have hpm := mass_mono hμ (Finset.image_subset_image hp (f := (ι : Y → X)))
  have hsm := mass_mono hμ (Finset.image_subset_image hs (f := (ι : Y → X)))
  have he := partitionColourEnergy_patch_le hμ ι p q (Prod.fst ∘ decode) f
    (fun y => (decode (q y)).2)
  have hpl := mul_le_mul_of_nonneg_left hpm
    (by positivity : (0 : ℝ) ≤ 2 * Fintype.card C)
  have hsl := mul_le_mul_of_nonneg_left hsm (by norm_num : (0 : ℝ) ≤ 4)
  linarith only [he, hpl, hsl]

/-- With one collapsed outside label, its actual mass is the only extra
charge beyond the errors of the same genuine joint decoder. -/
theorem partitionColourEnergy_collapseOutside_joint_le {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (ι : Y ↪ X) (p : X → A) (q : Y → B)
    (decode : B → A × C) (a₀ : A) (f : X → C) :
    partitionColourEnergy μ p f ≤
      partitionColourEnergy μ (collapseOutsidePartition ι q)
        (Function.extend ι (fun y => (decode (q y)).2) f) +
      (2 * Fintype.card C + 4) * mass μ
        ((changedLabels (fun y => (p (ι y), f (ι y))) (decode ∘ q)).image ι) +
      2 * Fintype.card C * mass μ (Finset.univ \ Finset.univ.image ι) := by
  have hp : changedLabels (p ∘ ι) ((Prod.fst ∘ decode) ∘ q) ⊆
      changedLabels (fun y => (p (ι y), f (ι y))) (decode ∘ q) := by
    simpa only [Function.comp_def] using changedLabels_postcomp_subset
      (fun y => (p (ι y), f (ι y))) (decode ∘ q) Prod.fst
  have hs : changedLabels (f ∘ ι) (fun y => (decode (q y)).2) ⊆
      changedLabels (fun y => (p (ι y), f (ι y))) (decode ∘ q) := by
    simpa only [Function.comp_def] using changedLabels_postcomp_subset
      (fun y => (p (ι y), f (ι y))) (decode ∘ q) Prod.snd
  have hpm := mass_mono hμ (Finset.image_subset_image hp (f := (ι : Y → X)))
  have hsm := mass_mono hμ (Finset.image_subset_image hs (f := (ι : Y → X)))
  have he := partitionColourEnergy_collapseOutside_le hμ ι p q (Prod.fst ∘ decode) a₀ f
    (fun y => (decode (q y)).2)
  have hpl := mul_le_mul_of_nonneg_left hpm
    (by positivity : (0 : ℝ) ≤ 2 * Fintype.card C)
  have hsl := mul_le_mul_of_nonneg_left hsm (by norm_num : (0 : ℝ) ≤ 4)
  linarith only [he, hpl, hsl]

end SingletonTransfer.Regularity
