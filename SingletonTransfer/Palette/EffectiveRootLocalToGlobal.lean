module

public import SingletonTransfer.Palette.EffectiveWeightedRootRepair
public import SingletonTransfer.Palette.EffectiveVertexPairParameters
public import SingletonTransfer.Palette.RootLocalToGlobal

/-! An executable local-to-global cutoff for the actual vertex-pair
root labelling, before the capacity and all weighted host data. -/

@[expose] public section

namespace SingletonTransfer.Palette
open WeightedKernel
universe u v
variable {ι : Type u} {W : ι → Type v} [Fintype ι]

/-- The arithmetic extension bound, with executable definitions throughout. -/
def effectiveRootExtensionBound (q p H : ℕ) : ℕ :=
  let B := q*p+3*q*q
  let C := p+1+q*(p+3*q+3)
  max (B+2*C+3) (B+H*(p+1+q*(C+3)))

theorem effectiveRootExtensionBound_eq (q p H : ℕ) :
    effectiveRootExtensionBound q p H = rootExtensionLocalBound q p H := rfl

def effectiveVertexPairLocalBound (A : ∀ i, Palette 3 (W i)) (q : ℕ) (hq : 5 ≤ q) (H : ℕ) : ℕ :=
  max (effectiveRootRepairBound A q H (effectiveVertexPairRepairTolerance_pos A q hq))
    (effectiveRootExtensionBound q (effectiveVertexPairPinningSize A q) H)

noncomputable section
attribute [local instance] Classical.propDecidable
variable [∀ i, Fintype (W i)]

theorem effectiveVertexPairLocalBound_spec
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (q : ℕ) (hq : 5 ≤ q) (H : ℕ) (hH3 : 3 ≤ H) (hH : ∀ i, Fintype.card (W i) ≤ H) :
    0 < effectiveVertexPairLocalBound A q hq H ∧
      ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) (1-(effectiveForbiddenGap A : ℝ)) →
        deficientCoordinateCapacity A ≤ a →
        ∀ m : ℕ, ∀ μ : Fin m → ℝ, IsProbabilityWeight μ → (∀ x, 0 < μ x) →
          ∀ Q : Palette 3 (Fin m), Q.Rainbow →
          Q.CoordinateDegreeAtLeast μ (phi q 3 a) →
          LocallyRootLabelled A Q q (effectiveVertexPairLocalBound A q hq H) →
            ∃ ρ : Fin m → Option (Fin q), ValidRootLabelling A Q ρ := by
  let κ := effectiveForbiddenGap A
  let ζ := effectiveVertexPairPinningTolerance A q
  let e := effectiveRootCrossTolerance q
  let p := effectiveVertexPairPinningSize A q
  let θ := effectiveVertexPairRepairTolerance A q hq
  have hκ : 0 < κ := effectiveForbiddenGap_pos A
  have hζ : 0 < ζ := effectiveRootPinningTolerance_pos q κ
  have he : 0 < e := effectiveRootCrossTolerance_pos q
  have hθ : 0 < θ := effectiveVertexPairRepairTolerance_pos A q hq
  have hcore := effectiveRootRepairCoreTolerance_spec (W := W) q hq hκ hζ he
  obtain ⟨hM₀,hrepair⟩ := effectiveRootRepairBound_spec A hA q H hH3 hH hθ
  let M₀ := effectiveRootRepairBound A q H hθ
  let M := max M₀ (rootExtensionLocalBound q p H)
  have hMeq : effectiveVertexPairLocalBound A q hq H = M := by
    rw [effectiveVertexPairLocalBound, effectiveRootExtensionBound_eq]
  refine ⟨by rw [hMeq]; exact hM₀.trans_le (le_max_left _ _), ?_⟩
  intro a ha hcap m μ hμ hpos Q hQ hdeg hlocal
  rw [hMeq] at hlocal
  have hlocal₀ : LocallyRootLabelled A Q q M₀ :=
    fun S hS => hlocal S (hS.trans (le_max_left _ _))
  obtain ⟨Q₀,ρ,hsub,hvalid,hcost⟩ := hrepair m μ hμ Q hQ hlocal₀
  obtain ⟨C⟩ := hcore (Fin m) A a ha hcap Q Q₀ μ hμ hdeg hsub ρ hvalid (by
    convert hcost using 1
    congr 1
    ext t
    simp only [Finset.mem_sdiff]
    rfl)
  refine ⟨C.outsideLabels, C.valid_outsideLabels_of_bounded_pinning hA hH3 hH hQ hμ hpos hdeg
    (Rat.cast_nonneg.mpr he.le) (effectiveRootCrossTolerance_budget q) ?_ (le_max_right _ _) hlocal⟩
  intro x hbad
  obtain ⟨U,hUc,hx,hforce⟩ := effectiveRootPinning_spec A q hκ (effectiveForbiddenGap_le_one A)
    (rootDataColors C.labels) (Fin m) C.dataPalette Q C.dataInto x C.dataWeight a hcap ha.2
    (C.data_probability hμ) (C.data_degree hμ) hbad
  exact ⟨U,hUc,hx,rootForcedOn_of_induced hx hforce⟩

end
end SingletonTransfer.Palette
