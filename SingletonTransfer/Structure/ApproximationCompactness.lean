module

public import SingletonTransfer.Structure.ApproximationQuantifiers
public import SingletonTransfer.Structure.HomProfiles

/-!
# Compactness reduction for actual finite approximation conclusions

It is enough to prove the finite output along sequences converging in every
homomorphism density.  A contrary sequence has a bad subsequence, and compactness
of the genuine finite profile cube gives a further convergent bad subsequence.
This uses no measurable-kernel representation theorem.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter Structure
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}

theorem NearExtremal.subsequence {F : ∀ i, KGraph k (C i)}
    {N : ℕ → ℕ} {G : ∀ j, KGraph k (Fin (N j))} (hG : NearExtremal F N G)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    NearExtremal F (N ∘ φ) (fun j => G (φ j)) :=
  ⟨hG.1.comp hφ.tendsto_atTop, fun j => hG.2.1 (φ j), hG.2.2.comp hφ.tendsto_atTop⟩

def HomConvergentApproximation (F : ∀ i, KGraph k (C i))
    (P : ℝ → (n : ℕ) → KGraph k (Fin n) → Prop) : Prop :=
  ∀ (N : ℕ → ℕ) (G : ∀ j, KGraph k (Fin (N j))), NearExtremal F N G →
    ∀ p : HomProfile k, p ∈ limitProfiles k →
      (∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (G j)) atTop (nhds (p A : ℝ))) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, P ε (N j) (G j)

/-- Homomorphism-profile compactness supplies the subsequence needed in the
finite approximation argument.  The output predicate remains unrestricted. -/
theorem sequentialApproximation_of_homConvergent
    {F : ∀ i, KGraph k (C i)} {P : ℝ → (n : ℕ) → KGraph k (Fin n) → Prop}
    (h : HomConvergentApproximation F P) : SequentialApproximation F P := by
  intro N G hG ε hε
  by_contra hbad
  have hfreq := (not_eventually.mp hbad).and_eventually
    (hG.1.eventually (eventually_ge_atTop 1))
  obtain ⟨φ, hφ, hbadφ⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨p, hp, ψ, hψ, hlim⟩ := exists_homDensity_subsequence
    (N ∘ φ) (fun j => G (φ j)) (fun j => (hbadφ j).2)
  have hnear := (hG.subsequence hφ).subsequence hψ
  have hevent := h ((N ∘ φ) ∘ ψ) (fun j => G (φ (ψ j))) hnear p hp hlim ε hε
  obtain ⟨j, hj⟩ := hevent.exists
  exact (hbadφ (ψ j)).1 hj

theorem homConvergentApproximation_iff_sequential
    (F : ∀ i, KGraph k (C i)) (P : ℝ → (n : ℕ) → KGraph k (Fin n) → Prop) :
    HomConvergentApproximation F P ↔ SequentialApproximation F P := by
  refine ⟨sequentialApproximation_of_homConvergent, ?_⟩
  intro h N G hG _ _ _ ε hε
  exact h N G hG ε hε

/-- The uniform epsilon--delta formulation can therefore be established by
checking only genuinely homomorphism-convergent near-extremal sequences. -/
theorem homConvergentApproximation_iff_uniform
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (P : ℝ → (n : ℕ) → KGraph k (Fin n) → Prop) :
    HomConvergentApproximation F P ↔ UniformApproximation F P :=
  (homConvergentApproximation_iff_sequential F P).trans
    (sequentialApproximation_iff_uniform F hF P)

end SingletonTransfer.KGraph
