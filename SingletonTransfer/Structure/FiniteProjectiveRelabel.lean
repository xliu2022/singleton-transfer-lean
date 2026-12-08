module

public import SingletonTransfer.Structure.FiniteProjectiveExtension

/-!
# Reindexing actual projective limit laws

Compatibility of finite marginals under an embedding of coordinates implies
the same identity for the entire product law.  This will lift finite-sample
relabeling invariance to the infinite random hypergraph.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open MeasureTheory

variable {ι κ A : Type*} [MeasurableSpace A]

/-- Read coordinates from the image of a finite set under an embedding. -/
def finiteCoordinateReindex (f : ι ↪ κ) (J : Finset ι) :
    ((J.map f) → A) → (J → A) :=
  fun x j => x ⟨f j, Finset.mem_map.mpr ⟨j, j.property, rfl⟩⟩

theorem measurable_finiteCoordinateReindex (f : ι ↪ κ) (J : Finset ι) :
    Measurable (finiteCoordinateReindex (A := A) f J) :=
  .of_eval fun _ => measurable_pi_apply _

/-- Finite reindexing identities determine the reindexed infinite law. -/
theorem isProjectiveLimit_map_reindex
    {P : ∀ J : Finset κ, Measure (J → A)}
    {Q : ∀ J : Finset ι, Measure (J → A)}
    {μ : Measure (κ → A)} (hμ : IsProjectiveLimit μ P)
    (f : ι ↪ κ)
    (hf : ∀ J, (P (J.map f)).map (finiteCoordinateReindex f J) = Q J) :
    IsProjectiveLimit (μ.map (fun x i => x (f i))) Q := by
  intro J
  have hr : Measurable (fun x : κ → A => fun i : ι => x (f i)) :=
    .of_eval fun _ => measurable_pi_apply _
  have hJ : Measurable (J.restrict (π := fun _ => A)) :=
    .of_eval fun _ => measurable_pi_apply _
  have hmap : Measurable ((J.map f).restrict (π := fun _ => A)) :=
    .of_eval fun _ => measurable_pi_apply _
  rw [Measure.map_map hJ hr]
  have hcomp : J.restrict ∘ (fun x : κ → A => fun i => x (f i)) =
      finiteCoordinateReindex f J ∘ (J.map f).restrict := rfl
  rw [hcomp, ← Measure.map_map (measurable_finiteCoordinateReindex f J) hmap,
    hμ (J.map f), hf J]

/-- The constructed finite-state extension respects every finite marginal
reindexing identity. -/
theorem finiteProjectiveLimit_map_reindex [Finite A]
    {P : ∀ J : Finset κ, Measure (J → A)}
    {Q : ∀ J : Finset ι, Measure (J → A)}
    [∀ J, IsProbabilityMeasure (P J)] [∀ J, IsProbabilityMeasure (Q J)]
    (hP : IsProjectiveMeasureFamily P) (hQ : IsProjectiveMeasureFamily Q)
    (f : ι ↪ κ)
    (hf : ∀ J, (P (J.map f)).map (finiteCoordinateReindex f J) = Q J) :
    (finiteProjectiveLimit (α := fun _ : κ => A) hP).map (fun x i => x (f i)) =
      finiteProjectiveLimit (α := fun _ : ι => A) hQ :=
  (isProjectiveLimit_map_reindex
    (finiteProjectiveLimit_isProjectiveLimit (α := fun _ : κ => A) hP) f hf).unique
    (finiteProjectiveLimit_isProjectiveLimit (α := fun _ : ι => A) hQ)

end SingletonTransfer.Structure
