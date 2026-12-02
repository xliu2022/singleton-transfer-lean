module

public import SingletonTransfer.Palette.RootPatternTestability
public import SingletonTransfer.Palette.RootPatternQuotientCounts
public import SingletonTransfer.Palette.WeightedLabelledFamilyRemoval
public import SingletonTransfer.Palette.BoundedRootLabellingObstruction

/-!
# Genuine weighted repair into the root-deletion class

A local root-labelling assumption gives one global labelling with few actual
invalid images. Finite quotient counting controls every labelled pattern map,
and genuine weighted partite removal deletes a small mass of actual ordered
tuples. The finite bounded obstruction catalogue then certifies the repaired
root labelling, including the full forbidden family with its isolated colours.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

variable {ι : Type u} {W : ι → Type v} [∀ i, Fintype (W i)]

/-- Every prescribed bounded catalogue is repaired by actual tuple deletions,
with its local cutoff fixed before all host colours and their real weights. -/
theorem exists_weighted_rootLabelling_repair_bound
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (q H : ℕ) (hH3 : 3 ≤ H) (hH : ∀ i, Fintype.card (W i) ≤ H)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, ∀ μ : Fin m → ℝ,
      IsProbabilityWeight μ → ∀ Q : Palette 3 (Fin m), Q.Rainbow →
      LocallyRootLabelled A Q q M →
        ∃ Q₀ : Palette 3 (Fin m), ∃ ρ : Fin m → Option (Fin q),
          Q₀.tuples ⊆ Q.tuples ∧ ValidRootLabelling A Q₀ ρ ∧
            mass (piWeight (fun _ : Fin 3 => μ)) (Q.tuples \ Q₀.tuples) ≤ θ := by
  let B := RootPatternCatalogue A q H
  obtain ⟨δ, hδ, hremove⟩ := exists_weighted_labelled_family_removal
    (fun b : B => b.palette) (fun b => b.labels) (fun b => b.rainbow)
    (fun b => b.fullSupport) (fun b => b.tuples_nonempty) (by decide) hθ
  let C : ℝ := ((H+1)^H : ℕ)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨M, hM, htest⟩ := exists_rootPattern_testability_bound A q H
    (by omega) (div_pos hδ hC)
  refine ⟨M, hM, ?_⟩
  intro m μ hμ Q hQ hlocal
  obtain ⟨ρ, hρ⟩ := htest m μ hμ Q hlocal
  have hcopies (b : B) : labelledHomDensity b.palette b.labels Q ρ μ ≤ δ := by
    calc
      _ ≤ C * rootInvalidMass A Q ρ μ H :=
        labelledHomDensity_le_quotient_rootInvalidMass A b.palette b.labels b.invalid
          b.order_le Q ρ hμ
      _ ≤ C * (δ/C) := mul_le_mul_of_nonneg_left hρ hC.le
      _ = δ := mul_div_cancel₀ δ (ne_of_gt hC)
  obtain ⟨Q₀, hsub, hfree, hcost⟩ := hremove m μ hμ Q ρ hcopies
  refine ⟨Q₀, ρ, hsub, ?_, hcost⟩
  apply (validRootLabelling_iff_no_catalogue_hom A hA hH3 hH Q₀ (hQ.of_subset hsub) ρ).mpr
  intro b f hlabels
  have hf : f.toFun ∈ labelledHomCopies b.palette b.labels Q₀ ρ :=
    (mem_labelledHomCopies b.palette b.labels Q₀ ρ f.toFun).mpr ⟨f.map_tuple, hlabels⟩
  rw [hfree b] at hf
  exact Finset.notMem_empty _ hf

variable [Fintype ι]

/-- Finite forbidden families admit a uniform actual weighted root repair.
The local hypothesis is stated with genuine maps into the literal root class. -/
theorem exists_weighted_rootClass_repair_bound
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (q : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, ∀ μ : Fin m → ℝ,
      IsProbabilityWeight μ → ∀ Q : Palette 3 (Fin m), Q.Rainbow →
      (∀ S : Finset (Fin m), S.card ≤ M →
        ∃ T : FinitePalette 3, RootClass A q T.palette ∧
          Nonempty (Hom (Q.induce S) T.palette)) →
        ∃ Q₀ : Palette 3 (Fin m), Q₀.tuples ⊆ Q.tuples ∧
          (∃ T : FinitePalette 3, RootClass A q T.palette ∧ Nonempty (Hom Q₀ T.palette)) ∧
            mass (piWeight (fun _ : Fin 3 => μ)) (Q.tuples \ Q₀.tuples) ≤ θ := by
  let H := 3 + ∑ i, Fintype.card (W i)
  have hH3 : 3 ≤ H := Nat.le_add_right _ _
  have hH (i : ι) : Fintype.card (W i) ≤ H :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (Fintype.card (W j)))
      (Finset.mem_univ i)).trans (Nat.le_add_left _ 3)
  obtain ⟨M, hM, hrepair⟩ := exists_weighted_rootLabelling_repair_bound A hA q H hH3 hH hθ
  refine ⟨M, hM, ?_⟩
  intro m μ hμ Q hQ hlocal
  have hlabels : LocallyRootLabelled A Q q M := by
    intro S hS
    exact (exists_rootClass_hom_iff_rootLabelling A (Q.induce S)).mp (hlocal S hS)
  obtain ⟨Q₀, ρ, hsub, hvalid, hcost⟩ := hrepair m μ hμ Q hQ hlabels
  exact ⟨Q₀, hsub, (exists_rootClass_hom_iff_rootLabelling A Q₀).mpr
    ⟨ρ, hvalid.1, hvalid.2⟩, hcost⟩

end SingletonTransfer.Palette
