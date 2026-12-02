module

public import SingletonTransfer.Regularity.WeightedColourEnergy
public import SingletonTransfer.Regularity.InjectiveSourceExtension

/-!
# Transporting partitions to a common finite host

An actual injection embeds the new domain into the old host. On its image
we use the new partition. Keeping the old partition on the complement
costs no discarded-domain error; collapsing that complement instead pays
its actual weight. In both constructions the source is retained outside
the injected image and actual source edits are charged only once.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {X : Type u} {Y : Type v} {A : Type w} {B : Type z} {C : Type t}

/-- A common-host partition with the old labels retained outside the
actual new domain and the new labels distinguished by a separate tag. -/
def patchPartition (ι : Y ↪ X) (p : X → A) (q : Y → B) : X → A ⊕ B :=
  Function.extend ι (Sum.inr ∘ q) (Sum.inl ∘ p)

@[simp] theorem patchPartition_apply (ι : Y ↪ X) (p : X → A) (q : Y → B) (y : Y) :
    patchPartition ι p q (ι y) = Sum.inr (q y) :=
  ι.injective.extend_apply _ _ _

theorem decode_patchPartition (ι : Y ↪ X) (p : X → A) (q : Y → B) (decode : B → A) :
    Sum.elim id decode ∘ patchPartition ι p q = Function.extend ι (decode ∘ q) p := by
  funext x
  by_cases hx : ∃ y, ι y = x
  · obtain ⟨y, rfl⟩ := hx
    simp only [Function.comp_apply, patchPartition_apply, Sum.elim_inr, ι.injective.extend_apply]
  · simp only [Function.comp_apply, patchPartition, Function.extend_apply' _ _ x hx,
      Sum.elim_inl, id_eq]

/-- A common-host partition which uses one exceptional label outside the
actual new domain. -/
def collapseOutsidePartition (ι : Y ↪ X) (q : Y → B) : X → Option B :=
  Function.extend ι (some ∘ q) (fun _ => none)

@[simp] theorem collapseOutsidePartition_apply (ι : Y ↪ X) (q : Y → B) (y : Y) :
    collapseOutsidePartition ι q (ι y) = some (q y) :=
  ι.injective.extend_apply _ _ _

variable [Fintype X] [Fintype Y] [DecidableEq X]

/-- Exact actual partition-decoding errors after transport to the host. -/
theorem changedLabels_decode_patchPartition (ι : Y ↪ X) (p : X → A) (q : Y → B)
    (decode : B → A) :
    changedLabels p (Sum.elim id decode ∘ patchPartition ι p q) =
      (changedLabels (p ∘ ι) (decode ∘ q)).image ι := by
  rw [decode_patchPartition]
  exact changedLabels_extend_eq_image ι ι.injective p (decode ∘ q)

/-- Collapsing the outside partition can add errors only on the actual
complement of the injected domain. -/
theorem changedLabels_decode_collapseOutsidePartition_subset
    (ι : Y ↪ X) (p : X → A) (q : Y → B) (decode : B → A) (a₀ : A) :
    changedLabels p ((fun b : Option B => b.elim a₀ decode) ∘ collapseOutsidePartition ι q) ⊆
      (changedLabels (p ∘ ι) (decode ∘ q)).image ι ∪
        (Finset.univ \ Finset.univ.image ι) := by
  intro x hx
  by_cases hpre : ∃ y, ι y = x
  · obtain ⟨y, rfl⟩ := hpre
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨y, ?_, rfl⟩
    simpa only [mem_changedLabels, Function.comp_apply, collapseOutsidePartition_apply,
      Option.elim_some] using hx
  · apply Finset.mem_union_right
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
    exact hpre

variable [Fintype A] [Fintype B] [Fintype C]

/-- Changing the vertex domain causes no additional potential loss when
the old partition and source are genuinely kept on its complement. -/
theorem partitionColourEnergy_patch_le {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (ι : Y ↪ X) (p : X → A) (q : Y → B)
    (decode : B → A) (f : X → C) (g : Y → C) :
    partitionColourEnergy μ p f ≤
      partitionColourEnergy μ (patchPartition ι p q) (Function.extend ι g f) +
        2 * Fintype.card C * mass μ ((changedLabels (p ∘ ι) (decode ∘ q)).image ι) +
        4 * mass μ ((changedLabels (f ∘ ι) g).image ι) := by
  have h := partitionColourEnergy_le_of_decoder_source_edit hμ p
    (patchPartition ι p q) (Sum.elim id decode) f (Function.extend ι g f)
  rw [changedLabels_decode_patchPartition,
    changedLabels_extend_eq_image ι ι.injective f g] at h
  exact h

/-- A single exceptional outside label pays its actual weighted volume;
all source and retained decoder errors still use their actual images. -/
theorem partitionColourEnergy_collapseOutside_le {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (ι : Y ↪ X) (p : X → A) (q : Y → B)
    (decode : B → A) (a₀ : A) (f : X → C) (g : Y → C) :
    partitionColourEnergy μ p f ≤
      partitionColourEnergy μ (collapseOutsidePartition ι q) (Function.extend ι g f) +
        2 * Fintype.card C *
          (mass μ ((changedLabels (p ∘ ι) (decode ∘ q)).image ι) +
            mass μ (Finset.univ \ Finset.univ.image ι)) +
        4 * mass μ ((changedLabels (f ∘ ι) g).image ι) := by
  have he := partitionColourEnergy_le_of_decoder_source_edit hμ p
    (collapseOutsidePartition ι q) (fun b : Option B => b.elim a₀ decode)
    f (Function.extend ι g f)
  rw [changedLabels_extend_eq_image ι ι.injective f g] at he
  have hd := (mass_mono hμ
    (changedLabels_decode_collapseOutsidePartition_subset ι p q decode a₀)).trans
      (mass_union_le hμ _ _)
  have hscaled := mul_le_mul_of_nonneg_left hd
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg (Fintype.card C)))
  linarith only [he, hscaled]

/-- In a uniform ambient host, the injected errors are counted once and
normalized by the original host order, not the changing retained order. -/
theorem partitionColourEnergy_uniform_patch_le
    (ι : Y ↪ X) (p : X → A) (q : Y → B) (decode : B → A)
    (f : X → C) (g : Y → C) :
    partitionColourEnergy (uniformWeight X) p f ≤
      partitionColourEnergy (uniformWeight X) (patchPartition ι p q) (Function.extend ι g f) +
        2 * Fintype.card C * (((changedLabels (p ∘ ι) (decode ∘ q)).card : ℝ) /
          Fintype.card X) +
        4 * (((changedLabels (f ∘ ι) g).card : ℝ) / Fintype.card X) := by
  have h := partitionColourEnergy_patch_le (μ := uniformWeight X)
    (fun x : X => by dsimp [uniformWeight]; positivity) ι p q decode f g
  simpa only [mass_uniform, Finset.card_image_of_injective _ ι.injective] using h

end SingletonTransfer.Regularity
