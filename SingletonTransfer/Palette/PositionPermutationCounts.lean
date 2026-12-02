module

public import SingletonTransfer.Palette.PositionPermutation
public import SingletonTransfer.Palette.CopyCounts
public import SingletonTransfer.Palette.ShadowFaceFamily

/-! Exact completion weights, homomorphism counts, and actual supports are
unchanged by a common permutation of the named tuple positions. -/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v
variable {k : ℕ} {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]

theorem finiteTupleSupport_permutePositions (P : Palette k V) (σ : Equiv.Perm (Fin k)) :
    (P.permutePositions σ).finiteTupleSupport = P.finiteTupleSupport := by
  ext x
  simp only [mem_finiteTupleSupport]
  constructor
  · rintro ⟨t,ht,i,hi⟩
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨s,hs,σ i,hi⟩
  · rintro ⟨t,ht,i,hi⟩
    refine ⟨t ∘ σ,Finset.mem_image.mpr ⟨t,ht,rfl⟩,σ.symm i,?_⟩
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hi

theorem hom_condition_permutePositions (P : Palette k V) (Q : Palette k W)
    (σ : Equiv.Perm (Fin k)) (f : V → W) :
    (∀ t ∈ (P.permutePositions σ).tuples, f ∘ t ∈ (Q.permutePositions σ).tuples) ↔
      ∀ t ∈ P.tuples, f ∘ t ∈ Q.tuples := by
  constructor
  · intro h t ht
    have hh := (mem_permutePositions Q σ _).mp
      (h (t ∘ σ) (Finset.mem_image.mpr ⟨t,ht,rfl⟩))
    simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using hh
  · intro h t ht
    apply (mem_permutePositions Q σ _).mpr
    exact h (t ∘ σ.symm) ((mem_permutePositions P σ t).mp ht)

theorem homFunctions_permutePositions [Fintype V] [Fintype W]
    (P : Palette k V) (Q : Palette k W) (σ : Equiv.Perm (Fin k)) :
    homFunctions (P.permutePositions σ) (Q.permutePositions σ) = homFunctions P Q := by
  ext f
  simp only [mem_homFunctions,hom_condition_permutePositions]

theorem homDensity_permutePositions [Fintype V] [Fintype W]
    (P : Palette k V) (Q : Palette k W) (σ : Equiv.Perm (Fin k)) (μ : W → ℝ) :
    homDensity (P.permutePositions σ) (Q.permutePositions σ) μ = homDensity P Q μ := by
  simp only [homDensity,homFunctions_permutePositions]

theorem CompletionDegreeAtLeast.permutePositions [Fintype V]
    {P : Palette k V} {μ : V → ℝ} {d : ℝ}
    (hP : P.CompletionDegreeAtLeast μ d) (σ : Equiv.Perm (Fin k)) :
    (P.permutePositions σ).CompletionDegreeAtLeast μ d := by
  intro f x
  rw [completionSet_permutePositions]
  exact hP _ _

end SingletonTransfer.Palette
