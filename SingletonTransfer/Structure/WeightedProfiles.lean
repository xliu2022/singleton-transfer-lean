module

public import SingletonTransfer.Structure.JoinHomFormula

/-!
# Weighted finite palettes realize the join polynomial

These profiles use actual weighted homomorphism counts.  The main identity
identifies the triangular coordinate operator with the actual root extension
of a finite data hypergraph, including every isolated source vertex.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open WeightedKernel Palette
open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u v w
variable {k q : ℕ} {V : Type u} {U : Type v} {D : Type w}
  [Fintype V] [Fintype U] [Fintype D] [DecidableEq V] [DecidableEq U]

theorem homDensity_le_of_kgraphEmbedding {A : KGraph k V} {B : KGraph k U}
    (e : KGraph.Embedding A B) (P : Palette k D) {μ : D → ℝ} (hμ : IsProbabilityWeight μ) :
    homDensity B.toPalette P μ ≤ homDensity A.toPalette P μ :=
  homDensity_le_of_embedding ⟨e, e.injective, e.toHom.toPalette.map_tuple⟩ P hμ

theorem homDensity_relabel (A : KGraph k V) (e : V ≃ U)
    (P : Palette k D) {μ : D → ℝ} (hμ : IsProbabilityWeight μ) :
    homDensity (A.relabel e).toPalette P μ = homDensity A.toPalette P μ :=
  le_antisymm (homDensity_le_of_kgraphEmbedding (A.relabelEmbedding e) P hμ)
    (homDensity_le_of_kgraphEmbedding (A.relabelInverseEmbedding e) P hμ)

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
theorem homDensity_inducedTest (A : FiniteGraph k) (S : Finset (Fin A.1))
    (P : Palette k D) {μ : D → ℝ} (hμ : IsProbabilityWeight μ) :
    homDensity (inducedTest A S).2.toPalette P μ =
      homDensity (A.2.toPalette.induce S) P μ := by
  classical
  by_cases hS : S = Finset.univ
  · subst S
    rw [inducedTest_univ]
    exact le_antisymm (homDensity_le_of_embedding (induceEmbedding A.2.toPalette _) P hμ)
      (homDensity_le_of_embedding
        ((Embedding.refl A.2.toPalette).toInduce _ (fun _ => Finset.mem_univ _)) P hμ)
  · have he : inducedTest A S =
        (⟨S.card, (A.2.induce S).relabel (Finset.equivFinOfCardEq rfl)⟩ : FiniteGraph k) := by
      unfold inducedTest
      exact ite_eq_right hS
    rw [he]
    rw [homDensity_relabel _ _ P hμ]
    change homDensity (A.2.clone Subtype.val).toPalette P μ = _
    rw [KGraph.toPalette_clone]
    rfl

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
def weightedHomProfile (P : Palette k D) (μ : D → ℝ) (hμ : IsProbabilityWeight μ) :
    HomProfile k := fun A =>
  ⟨homDensity A.2.toPalette P μ,
    homDensity_nonneg _ _ hμ.1,
    mass_le_one (isProbabilityWeight_pi (fun _ : Fin A.1 => hμ)) _⟩

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
theorem rootExtensionWeight_probability {μ : D → ℝ} (hμ : IsProbabilityWeight μ)
    {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + q * w = 1) :
    IsProbabilityWeight (Sum.elim (fun d => b * μ d) (fun _ : Fin q => w)) := by
  constructor
  · intro x
    cases x with
    | inl d => exact mul_nonneg hb (hμ.1 d)
    | inr r => exact hw
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hμ.2, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hmass

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
/-- The abstract-looking coordinate polynomial is the exact finite join formula. -/
theorem weightedHomProfile_rootExtension (P : Palette k D) {μ : D → ℝ}
    (hμ : IsProbabilityWeight μ) {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hmass : b + q * w = 1) :
    weightedHomProfile (P.rootExtension q)
        (Sum.elim (fun d => b * μ d) (fun _ => w))
        (rootExtensionWeight_probability hμ hb hw hmass) =
      joinProfile q b w hb hw hmass (weightedHomProfile P μ hμ) := by
  funext A
  apply Subtype.ext
  change homDensity A.2.toPalette (P.rootExtension q)
    (Sum.elim (fun d => b * μ d) (fun _ => w)) = _
  rw [homDensity_rootExtension]
  change _ = joinProfileCoordinate q b w (weightedHomProfile P μ hμ) A
  unfold joinProfileCoordinate
  apply Finset.sum_congr (by ext l; simp)
  intro l _
  simp only [weightedHomProfile]
  rw [homDensity_inducedTest A (labelData l) P hμ]
  rfl

end SingletonTransfer.Structure
