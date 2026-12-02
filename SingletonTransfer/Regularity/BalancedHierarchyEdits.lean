module

public import SingletonTransfer.Regularity.ApproxEquitableCells
public import SingletonTransfer.Regularity.BalancedProfileEdits
public import SingletonTransfer.Regularity.UniformHierarchyEdits

/-!
# Uniform edits preserving a balanced approximate hierarchy

One positive tolerance is chosen before all vertex classes and actual
hierarchies. The input regularity pays for counting once. After edits,
regularity and approximate cell sizes follow from stability, while both
profile-volume bounds are transported through the actual edit counts.
The output regularity errors need not satisfy another counting budget.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I]

/-- Uniformly small actual label edits preserve a regular approximately
equitable hierarchy, balanced complete profiles, and every boundary colour.
The tolerance precedes the vertex classes and both actual labelings. -/
theorem exists_balanced_hierarchy_edit_tolerance (s : ℕ) (a : ℕ → ℕ)
    (q : Finset I → ℕ) (δ ε : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j)
    (hε : ∀ j ∈ Finset.Icc 2 s, 0 < ε j)
    {σ σ' : ℝ} (hσ0 : 0 ≤ σ) (hσσ' : σ < σ') (hσ' : σ' < 1)
    (hcount : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    (hgap : ∀ j ∈ Finset.Icc 2 s,
      δ j < ((1 - σ) / Fintype.card (Profile I s a)) * (ε j) ^ 2) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (P Q : Labeling V s a),
        RegularCells P q δ →
        (∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
          θ * Fintype.card (LocalVertices V Y.val)) →
        RegularCells Q q ε ∧ ApproxEquitableCells Q ε ∧
          (∀ p : Profile I s a,
            (1 - σ') * ((Fintype.card (∀ i, V i) : ℝ) /
                Fintype.card (Profile I s a)) ≤ (fiber Q p).card ∧
            ((fiber Q p).card : ℝ) ≤ (1 + σ') *
              ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) ∧
            (fiber Q p).Nonempty) ∧
          (∀ (p : Profile I s a) (X : ↥(completeFaces (I := I) s)),
            (∀ c : Fin (a X.val.card),
              (relation Q (Function.update p X c) X.val).Nonempty) ∧
            (Finset.univ.image (fun c : Fin (a X.val.card) =>
              relation Q (Function.update p X c) X.val)).card = a X.val.card) := by
  classical
  let : DecidableEq I := fun x y => Classical.propDecidable (x = y)
  have hσ : σ < 1 := hσσ'.trans hσ'
  obtain ⟨θ₀, hθ₀, hregular⟩ := exists_uniform_hierarchy_edit_tolerance
    (I := I) s a q δ ε ha1 ha hq hδ hε hσ hcount hgap
  let L : ℝ := Fintype.card (Profile I s a)
  let M : ℝ := (completeFaces (I := I) s).card
  have hL : 0 < L := Nat.cast_pos.mpr (card_profile_pos I s a ha1 ha)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  let κ : ℝ := (σ' - σ) / (L * (M + 1))
  have hden : 0 < L * (M + 1) := by positivity
  have hκ : 0 < κ := div_pos (sub_pos.mpr hσσ') hden
  let θ : ℝ := min θ₀ κ
  have hθ : 0 < θ := lt_min hθ₀ hκ
  have hbudget : σ + L * (M * θ) ≤ σ' := by
    have hb : θ * (L * (M + 1)) ≤ σ' - σ :=
      (le_div_iff₀ hden).mp (min_le_right θ₀ κ)
    have hnonneg : 0 ≤ L * θ := mul_nonneg hL.le hθ.le
    nlinarith only [hb, hnonneg]
  refine ⟨θ, hθ, ?_⟩
  intro V _ _ P Q hreg hedit
  have hedit₀ (Y : ↥(completeFaces (I := I) s)) :
      ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
        θ₀ * Fintype.card (LocalVertices V Y.val) :=
    (hedit Y).trans (mul_le_mul_of_nonneg_right (min_le_left θ₀ κ) (Nat.cast_nonneg _))
  have hQ := (hregular V P Q hreg hedit₀).1
  have hPbalance := balancedProfiles_of_regularCells P q δ ha1 ha hq hδ hreg hσ hcount
  have hsum : (∑ _Y : ↥(completeFaces (I := I) s), θ) = M * θ := by
    simp [M]
  have hQbalance : BalancedProfiles Q σ' := hPbalance.edit Q (fun _ => θ) hedit (by
    rw [hsum]
    exact hbudget)
  have hQapprox := hQ.approxEquitableCells ha hq (fun j hj => (hε j hj).le)
  have hprofiles (p : Profile I s a) :
      (1 - σ') * ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) ≤
          (fiber Q p).card ∧
        ((fiber Q p).card : ℝ) ≤ (1 + σ') *
          ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) ∧
        (fiber Q p).Nonempty :=
    ⟨(hQbalance.bounds p).1, (hQbalance.bounds p).2, hQbalance.fiber_nonempty hσ' p⟩
  have hσ'0 : 0 ≤ σ' := hσ0.trans hσσ'.le
  exact ⟨hQ, hQapprox, hprofiles, hQbalance.boundary_cells_full (by linarith)⟩

end SingletonTransfer.Regularity.ComplexPartition
