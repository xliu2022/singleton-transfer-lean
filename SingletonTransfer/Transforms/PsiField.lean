module

public import SingletonTransfer.Transforms.Psi
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

namespace SingletonTransfer

/-- Rational operations preserve membership in any subfield of the reals. -/
theorem psi_mem_subfield (K : Subfield ℝ) (q : ℕ) {a : ℝ} (ha : a ∈ K) :
    psi q a ∈ K := by
  exact K.sub_mem K.one_mem (K.div_mem (K.sub_mem K.one_mem ha)
    (K.add_mem K.one_mem (K.mul_mem (natCast_mem K q) (K.sub_mem K.one_mem ha))))

theorem psi_mem_subfield_iff (K : Subfield ℝ) (q : ℕ) {a : ℝ} (ha : a ≤ 1) :
    psi q a ∈ K ↔ a ∈ K := by
  constructor
  · intro h
    have hi : 1 - (1 - psi q a) / (1 - (q : ℝ) * (1 - psi q a)) ∈ K :=
      K.sub_mem K.one_mem (K.div_mem (K.sub_mem K.one_mem h)
        (K.sub_mem K.one_mem (K.mul_mem (natCast_mem K q) (K.sub_mem K.one_mem h))))
    simpa only [psi_inverse q ha] using hi
  · exact psi_mem_subfield K q

/-- Equality of the generated subfields; these are Q(a) and Q(Ψ_q(a)). -/
theorem psi_subfield_closure (q : ℕ) {a : ℝ} (ha : a ≤ 1) :
    Subfield.closure ({psi q a} : Set ℝ) = Subfield.closure ({a} : Set ℝ) := by
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact psi_mem_subfield _ _ (Subfield.subset_closure (Set.mem_singleton a))
  · apply Subfield.closure_le.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact (psi_mem_subfield_iff _ q ha).mp
      (Subfield.subset_closure (Set.mem_singleton _))

theorem isAlgebraic_psi_iff (q : ℕ) {a : ℝ} (ha : a ≤ 1) :
    IsAlgebraic ℚ (psi q a) ↔ IsAlgebraic ℚ a := by
  simpa only [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff] using
    psi_mem_subfield_iff (algebraicClosure ℚ ℝ).toSubfield q ha


end SingletonTransfer
