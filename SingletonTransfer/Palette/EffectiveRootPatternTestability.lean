module

public import SingletonTransfer.Palette.RootPatternTestability
public import SingletonTransfer.Constructions.EffectiveMixedCSPTestability

/-! A computable rational local cutoff controls actual weighted invalid
root patterns, uniformly before all palette orders and real weights. -/

@[expose] public section

namespace SingletonTransfer.Palette

open FiniteCSP

/-- The cutoff depends only on the label count, pattern order and rational error. -/
def effectiveRootPatternBound (q H : ℕ) {ε : ℚ} (hε : 0 < ε) : ℕ :=
  effectiveMixedCSPTestabilityBound H (q+1) hε

universe u v
variable {ι : Type u} {W : ι → Type v}

theorem effectiveRootPatternBound_spec (A : ∀ i, Palette 3 (W i))
    (q H : ℕ) (hH : 0 < H) {ε : ℚ} (hε : 0 < ε) :
    0 < effectiveRootPatternBound q H hε ∧
      ∀ m : ℕ, ∀ μ : Fin m → ℝ, IsProbabilityWeight μ →
        ∀ Q : Palette 3 (Fin m),
          LocallyRootLabelled A Q q (effectiveRootPatternBound q H hε) →
            ∃ ρ : Fin m → Option (Fin q), rootInvalidMass A Q ρ μ H ≤ (ε : ℝ) := by
  obtain ⟨hM, htest⟩ := effectiveMixedCSPTestabilityBound_weighted_spec H (q+1)
    hH (Nat.succ_pos _) hε
  refine ⟨hM, ?_⟩
  intro m μ hμ Q hQ
  obtain ⟨σ, hσ⟩ := htest m μ hμ (rootPatternSystem A Q q H) hQ.locallySatisfiable
  exact ⟨(rootLabelCode q).symm ∘ σ,
    (rootPatternSystem_weightedViolations A Q σ μ).symm.trans_le hσ⟩

end SingletonTransfer.Palette
