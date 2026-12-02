module

public import SingletonTransfer.Palette.WeightedLabelledRemoval
public import SingletonTransfer.Regularity.LowerErrorBudget

/-! Simultaneous actual weighted removal of a finite labelled pattern family. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

theorem labelledHomCopies_mono {k : ℕ} {I : Type u} [Fintype I]
    {V : Type v} [Fintype V] {L : Type w}
    (P : Palette k I) (ℓ : I → L) {Q₀ Q : Palette k V} (ρ : V → L)
    (hQ : Q₀.tuples ⊆ Q.tuples) :
    labelledHomCopies P ℓ Q₀ ρ ⊆ labelledHomCopies P ℓ Q ρ := by
  intro f hf
  obtain ⟨hmap, hlabels⟩ := (mem_labelledHomCopies P ℓ Q₀ ρ f).mp hf
  exact (mem_labelledHomCopies P ℓ Q ρ f).mpr ⟨fun t ht => hQ (hmap t ht), hlabels⟩

variable {k : ℕ} {ι : Type u} [Fintype ι] {s : ι → ℕ} {L : Type v}

/-- A finite collection of actual weighted pattern repairs shares one
positive threshold and one total ordered-tuple deletion allowance. -/
theorem exists_weighted_labelled_family_removal
    (P : ∀ i, Palette k (Fin (s i))) (ℓ : ∀ i, Fin (s i) → L)
    (hP : ∀ i, (P i).Rainbow) (hfull : ∀ i, (P i).FullTupleSupport)
    (hne : ∀ i, (P i).tuples.Nonempty) (hk : 3 ≤ k)
    {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∀ μ : Fin m → ℝ,
      IsProbabilityWeight μ → ∀ Q : Palette k (Fin m), ∀ ρ : Fin m → L,
      (∀ i, labelledHomDensity (P i) (ℓ i) Q ρ μ ≤ δ) →
        ∃ Q₀ : Palette k (Fin m), Q₀.tuples ⊆ Q.tuples ∧
          (∀ i, labelledHomCopies (P i) (ℓ i) Q₀ ρ = ∅) ∧
            mass (piWeight (fun _ : Fin k => μ)) (Q.tuples \ Q₀.tuples) ≤ a := by
  let b : ℝ := a / ((Fintype.card ι : ℝ)+1)
  have hb : 0 < b := by dsimp [b]; positivity
  choose δ hδ hremove using fun i =>
    exists_weighted_labelled_removal (P i) (hP i) (hfull i) (hne i) hk (ℓ i) hb
  refine ⟨Regularity.finiteLowerBound δ, Regularity.finiteLowerBound_pos δ hδ, ?_⟩
  intro m μ hμ Q ρ hcopies
  have hrep (i : ι) := hremove i m μ hμ Q ρ
    ((hcopies i).trans (Regularity.finiteLowerBound_le δ i))
  choose Qᵢ hsub hfree hcost using hrep
  let Q₀ : Palette k (Fin m) := ⟨Q.tuples.filter fun t => ∀ i, t ∈ (Qᵢ i).tuples⟩
  refine ⟨Q₀, Finset.filter_subset _ _, ?_, ?_⟩
  · intro i
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have hsubi : Q₀.tuples ⊆ (Qᵢ i).tuples := fun _ ht => (Finset.mem_filter.mp ht).2 i
    have hi := labelledHomCopies_mono (P i) (ℓ i) ρ hsubi hf
    rw [hfree i] at hi
    exact Finset.notMem_empty _ hi
  · have hdel : Q.tuples \ Q₀.tuples ⊆
        Finset.univ.biUnion (fun i => Q.tuples \ (Qᵢ i).tuples) := by
      intro t ht
      obtain ⟨htQ, ht₀⟩ := Finset.mem_sdiff.mp ht
      have hnot : ¬ ∀ i, t ∈ (Qᵢ i).tuples :=
        fun hall => ht₀ (Finset.mem_filter.mpr ⟨htQ, hall⟩)
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨htQ, hi⟩⟩
    have hn := (isProbabilityWeight_pi (fun _ : Fin k => hμ)).1
    have hformula : b * ((Fintype.card ι : ℝ)+1) = a := div_mul_cancel₀ a (by positivity)
    calc
      _ ≤ mass (piWeight (fun _ : Fin k => μ))
          (Finset.univ.biUnion (fun i => Q.tuples \ (Qᵢ i).tuples)) := mass_mono hn hdel
      _ ≤ ∑ i, mass (piWeight (fun _ : Fin k => μ)) (Q.tuples \ (Qᵢ i).tuples) :=
        mass_biUnion_le hn Finset.univ _
      _ ≤ ∑ _i : ι, b := Finset.sum_le_sum fun i _ => hcost i
      _ = (Fintype.card ι : ℝ)*b := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a := by nlinarith only [hb, hformula]

end SingletonTransfer.Palette
