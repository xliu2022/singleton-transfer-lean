module

public import SingletonTransfer.Weighted.RootPartitionFibers

/-! Choosing a genuine root above a specified section threshold. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

universe u
variable {R : Type u}
attribute [local instance] Classical.propDecidable

def thresholdRootLabel (p : R → ℝ) (a : ℝ) : Option R :=
  if h : ∃ l, a < p l then some (Classical.choose h) else none

theorem thresholdRootLabel_some {p : R → ℝ} {a : ℝ} {l : R}
    (h : thresholdRootLabel p a = some l) : a < p l := by
  unfold thresholdRootLabel at h
  split_ifs at h with hh
  · have he := Option.some.inj h
    exact he ▸ Classical.choose_spec hh

theorem thresholdRootLabel_none {p : R → ℝ} {a : ℝ}
    (h : thresholdRootLabel p a = none) (l : R) : p l ≤ a := by
  by_contra hn
  have hh : ∃ l, a < p l := ⟨l,lt_of_not_ge hn⟩
  simp only [thresholdRootLabel,dite_eq_left hh,reduceCtorEq] at h

end SingletonTransfer
