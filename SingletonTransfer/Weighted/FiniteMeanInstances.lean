module

public import SingletonTransfer.Weighted.Kernel

/-! Finite means do not depend on the chosen enumeration instance. -/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

universe u

theorem mean_instances {X : Type u} (F G : Fintype X) (μ f : X → ℝ) :
    @mean X F μ f = @mean X G μ f := by
  cases Subsingleton.elim F G
  rfl

end SingletonTransfer.WeightedKernel
