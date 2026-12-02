import SingletonTransfer.Weighted.FiniteMeanInstances
import SingletonTransfer.Palette.Weight

/-! Finite probability weights do not depend on the enumeration instance. -/

namespace SingletonTransfer.WeightedKernel

universe u

theorem probabilityWeight_instances {X : Type u} (F G : Fintype X) (μ : X → ℝ) :
    @Palette.IsProbabilityWeight X F μ ↔ @Palette.IsProbabilityWeight X G μ := by
  cases Subsingleton.elim F G
  rfl

end SingletonTransfer.WeightedKernel
