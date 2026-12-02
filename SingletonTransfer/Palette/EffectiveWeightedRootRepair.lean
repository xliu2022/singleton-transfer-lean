module

public import SingletonTransfer.Palette.EffectiveLabelledRootRemoval
public import SingletonTransfer.Palette.RootPatternQuotientCounts
public import SingletonTransfer.Palette.BoundedRootLabellingObstruction

/-! A genuinely computable root-repair cutoff for arbitrary finite real
probability weights, proved from the actual hierarchy, deletion and CSP
constructions. -/

@[expose] public section

namespace SingletonTransfer.Palette
open WeightedKernel
open scoped BigOperators
universe u v
variable {ι : Type u} {W : ι → Type v} [∀ i, Fintype (W i)]

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The displayed cutoff gives actual weighted repair into a valid root
labelling, uniformly before all finite hosts and all real weights. -/
theorem effectiveRootRepairBound_spec
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (q H : ℕ) (hH3 : 3 ≤ H) (hH : ∀ i, Fintype.card (W i) ≤ H)
    {θ : ℚ} (hθ : 0 < θ) :
    0 < effectiveRootRepairBound A q H hθ ∧
      ∀ m : ℕ, ∀ μ : Fin m → ℝ, IsProbabilityWeight μ →
        ∀ Q : Palette 3 (Fin m), Q.Rainbow →
        LocallyRootLabelled A Q q (effectiveRootRepairBound A q H hθ) →
          ∃ Q₀ : Palette 3 (Fin m), ∃ ρ : Fin m → Option (Fin q),
            Q₀.tuples ⊆ Q.tuples ∧ ValidRootLabelling A Q₀ ρ ∧
              mass (piWeight (fun _ : Fin 3 => μ)) (Q.tuples \ Q₀.tuples) ≤ (θ : ℝ) := by
  obtain ⟨hM,htest⟩ := effectiveRootPatternBound_spec A q H (by omega)
    (effectiveRootRepairTestTolerance_pos q H hθ)
  refine ⟨hM,?_⟩
  intro m μ hμ Q hQ hlocal
  obtain ⟨ρ,hρ⟩ := htest m μ hμ Q hlocal
  let C : ℝ := ((H+1)^H : ℕ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hformula : C*(effectiveRootRepairTestTolerance q H θ : ℝ) =
      (effectiveRootRepairCopyTolerance q H θ : ℝ) := by
    rw [effectiveRootRepairTestTolerance, Rat.cast_div, Rat.cast_natCast]
    exact mul_div_cancel₀ _ (ne_of_gt hC)
  have hcopies (B : RootPatternCatalogue A q H) :
      labelledHomDensity B.palette B.labels Q ρ μ ≤ (effectiveRootRepairCopyTolerance q H θ : ℝ) := by
    calc
      _ ≤ C*rootInvalidMass A Q ρ μ H :=
        labelledHomDensity_le_quotient_rootInvalidMass A B.palette B.labels B.invalid B.order_le Q ρ hμ
      _ ≤ C*(effectiveRootRepairTestTolerance q H θ : ℝ) := mul_le_mul_of_nonneg_left hρ hC.le
      _ = _ := hformula
  obtain ⟨Q₀,hsub,hfree,hcost⟩ := effective_labelled_root_family_removal A q H hθ m μ hμ Q ρ hcopies
  refine ⟨Q₀,ρ,hsub,?_,hcost⟩
  apply (validRootLabelling_iff_no_catalogue_hom A hA hH3 hH Q₀ (hQ.of_subset hsub) ρ).mpr
  intro B f hlabels
  have hf : f.toFun ∈ labelledHomCopies B.palette B.labels Q₀ ρ :=
    (mem_labelledHomCopies B.palette B.labels Q₀ ρ f.toFun).mpr ⟨f.map_tuple,hlabels⟩
  rw [hfree B] at hf
  exact Finset.notMem_empty _ hf

end

variable [Fintype ι]

/-- A computable root-class cutoff for an arbitrary finite forbidden family. -/
def effectiveRootClassRepairBound (A : ∀ i, Palette 3 (W i))
    (q : ℕ) {θ : ℚ} (hθ : 0 < θ) : ℕ :=
  effectiveRootRepairBound A q (3 + ∑ i, Fintype.card (W i)) hθ

noncomputable section
attribute [local instance] Classical.propDecidable

theorem effectiveRootClassRepairBound_spec
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (q : ℕ) {θ : ℚ} (hθ : 0 < θ) :
    0 < effectiveRootClassRepairBound A q hθ ∧
      ∀ m : ℕ, ∀ μ : Fin m → ℝ, IsProbabilityWeight μ →
        ∀ Q : Palette 3 (Fin m), Q.Rainbow →
        (∀ S : Finset (Fin m), S.card ≤ effectiveRootClassRepairBound A q hθ →
          ∃ T : FinitePalette 3, RootClass A q T.palette ∧ Nonempty (Hom (Q.induce S) T.palette)) →
          ∃ Q₀ : Palette 3 (Fin m), Q₀.tuples ⊆ Q.tuples ∧
            (∃ T : FinitePalette 3, RootClass A q T.palette ∧ Nonempty (Hom Q₀ T.palette)) ∧
              mass (piWeight (fun _ : Fin 3 => μ)) (Q.tuples \ Q₀.tuples) ≤ (θ : ℝ) := by
  let H := 3 + ∑ i, Fintype.card (W i)
  have hH3 : 3 ≤ H := Nat.le_add_right _ _
  have hH (i : ι) : Fintype.card (W i) ≤ H :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (Fintype.card (W j)))
      (Finset.mem_univ i)).trans (Nat.le_add_left _ 3)
  obtain ⟨hM,hrepair⟩ := effectiveRootRepairBound_spec A hA q H hH3 hH hθ
  refine ⟨hM,?_⟩
  intro m μ hμ Q hQ hlocal
  have hlabels : LocallyRootLabelled A Q q (effectiveRootRepairBound A q H hθ) := by
    intro S hS
    exact (exists_rootClass_hom_iff_rootLabelling A (Q.induce S)).mp (hlocal S hS)
  obtain ⟨Q₀,ρ,hsub,hvalid,hcost⟩ := hrepair m μ hμ Q hQ hlabels
  exact ⟨Q₀,hsub,(exists_rootClass_hom_iff_rootLabelling A Q₀).mpr ⟨ρ,hvalid.1,hvalid.2⟩,hcost⟩

end
end SingletonTransfer.Palette
