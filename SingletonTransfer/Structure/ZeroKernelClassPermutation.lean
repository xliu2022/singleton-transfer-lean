module

public import SingletonTransfer.Structure.ZeroKernelCanonical

/-! # Uniqueness of the positive root classes up to permutation and null sets -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ZeroKernel

open MeasureTheory Set

universe u
variable {X : Type u} [MeasurableSpace X]

/-- Any second collection of the prescribed number of disjoint zero squares
of the prescribed positive mass is a permutation of the actual zero classes,
modulo null sets. -/
theorem exists_perm_zeroClasses_ae_eq
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X → X → ℝ)
    {q : ℕ} (A B : Fin q → Set X)
    (hAdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hrel : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    {w : ℝ} (hw : 0 < w) (hAmass : ∀ i, μ.real (A i) = w)
    (hBmeas : ∀ i, MeasurableSet (B i))
    (hBdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hBmass : ∀ i, μ.real (B i) = w)
    (hBzero : ∀ i, ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      x ∈ B i → y ∈ B i → K x y = 0) :
    ∃ e : Equiv.Perm (Fin q), ∀ i, B i =ᵐ[μ] A (e i) := by
  classical
  have hBpos : ∀ i, μ (B i) ≠ 0 := by
    intro i hz
    have hr : μ.real (B i) = 0 := by simp [measureReal_def, hz]
    rw [hBmass] at hr
    exact (ne_of_gt hw) hr
  choose f hf using fun i => positive_zero_square_eq_class μ K A hAdisj hrel
    hAmass (B i) (hBmeas i) (hBpos i) (hBmass i) (hBzero i)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have heq : B i =ᵐ[μ] B j := (hf i).trans (hij ▸ (hf j).symm)
    have hi : B i ∩ B j =ᵐ[μ] B i := by
      filter_upwards [heq] with x hx
      change (x ∈ B i ∧ x ∈ B j) = (x ∈ B i)
      simp only [hx, and_self]
    have hz : μ (B i) = 0 := by
      rw [← measure_congr hi, Set.disjoint_iff_inter_eq_empty.mp (hBdisj hne), measure_empty]
    exact hBpos i hz
  let e := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  exact ⟨e, hf⟩

end SingletonTransfer.Structure.ZeroKernel
