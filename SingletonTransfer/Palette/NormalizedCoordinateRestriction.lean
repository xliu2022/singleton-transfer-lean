module

public import SingletonTransfer.Palette.CoordinateDegreeCloning
public import SingletonTransfer.Palette.CoordinateDeletion
public import SingletonTransfer.Palette.Induced
public import SingletonTransfer.Weighted.NormalizedRestriction

/-!
# Coordinate degrees on an actual normalized surviving color set

Changing the remaining independent coordinate laws costs at most their
finite law distances. Conditioning on a surviving color set therefore
loses at most twice its deleted mass per free coordinate.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {k : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

theorem conditionalDegree_eq_mean_section (P : Palette (k + 1) V)
    (μ : V → ℝ) (s : Fin (k + 1)) (x : V) :
    conditionalDegree P μ s x =
      mean (piWeight (fun _ : Fin k => μ))
        (fun t => if Fin.insertNth s x t ∈ P.tuples then (1 : ℝ) else 0) := by
  rw [conditionalDegree_eq_section]
  simp only [mean, piWeight, mul_ite, mul_one, mul_zero]

theorem abs_conditionalDegree_sub_le_lawDistance (P : Palette (k + 1) V)
    {μ ν : V → ℝ} (hμ : IsProbabilityWeight μ) (hν : IsProbabilityWeight ν)
    (s : Fin (k + 1)) (x : V) :
    |conditionalDegree P μ s x - conditionalDegree P ν s x| ≤
      (k : ℝ) * lawDistance μ ν := by
  rw [conditionalDegree_eq_mean_section, conditionalDegree_eq_mean_section]
  have h := abs_mean_sub_le_lawDistance
    (piWeight (fun _ : Fin k => μ)) (piWeight (fun _ : Fin k => ν))
    (fun t => if Fin.insertNth s x t ∈ P.tuples then (1 : ℝ) else 0)
    (fun t => by split <;> norm_num)
  have hp := lawDistance_pi_le (fun _ : Fin k => hμ) (fun _ : Fin k => hν)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hp
  exact h.trans hp

theorem conditionalDegree_induce_normalized_lower (P : Palette (k + 1) V)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) (C : Finset V)
    (hC : 0 < mass μ C) (s : Fin (k + 1)) (x : C) :
    conditionalDegree P μ s x.val - 2 * (k : ℝ) * mass μ Cᶜ ≤
      conditionalDegree (P.induce C) (normalizedRestriction μ C) s x := by
  have h := abs_conditionalDegree_sub_le_lawDistance P hμ
    (isProbabilityWeight_conditionedOn hμ.1 C hC) s x.val
  rw [lawDistance_conditionedOn hμ C hC] at h
  have he : conditionalDegree (P.induce C) (normalizedRestriction μ C) s x =
      conditionalDegree P (conditionedOn μ C) s x.val := by
    change conditionalDegree (P.clone Subtype.val) (normalizedRestriction μ C) s x = _
    rw [conditionalDegree_clone, pushWeight_normalizedRestriction]
  rw [he]
  have hle := (le_abs_self _).trans h
  linarith only [hle]

/-- Small actual tuple loss gives a large surviving color set whose
normalized induced relation retains every supported ternary degree. -/
theorem exists_normalized_coordinate_core (P Q : Palette 3 V)
    (hPQ : Q.tuples ⊆ P.tuples) {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    {d ε τ : ℝ} (hdeg : P.CoordinateDegreeAtLeast μ d) (hτ : 0 < τ)
    (hcost : mass (piWeight (fun _ : Fin 3 => μ)) (P.tuples \ Q.tuples) ≤ ε)
    (hsmall : 3 * ε / τ < 1) :
    ∃ C : Finset V, 0 < mass μ C ∧ mass μ Cᶜ ≤ 3 * ε / τ ∧
      (Q.induce C).CoordinateDegreeAtLeast (normalizedRestriction μ C)
        (d - τ - 12 * ε / τ) := by
  obtain ⟨C, hC, hloss⟩ := exists_small_coordinate_loss_set P Q hPQ hμ hτ hcost
  norm_num only [Nat.cast_ofNat] at hC
  have hCpos : 0 < mass μ C := by
    have hcompl := mass_compl_eq_one_sub hμ C
    linarith only [hC, hsmall, hcompl]
  refine ⟨C, hCpos, hC, ?_⟩
  intro s x hx
  have hxμ : 0 < μ x.val := by
    have hzero : μ x.val ≠ 0 := by
      intro he
      simp only [normalizedRestriction, he, zero_div, lt_self_iff_false] at hx
    exact lt_of_le_of_ne (hμ.1 _) (Ne.symm hzero)
  have hfirst := hloss s x.val x.property
  have hsecond := conditionalDegree_induce_normalized_lower Q hμ C hCpos s x
  norm_num only [Nat.cast_ofNat] at hsecond
  have hthird := hdeg s x.val hxμ
  have hbound : 4 * mass μ Cᶜ ≤ 12 * ε / τ := by
    calc
      _ ≤ 4 * (3 * ε / τ) := mul_le_mul_of_nonneg_left hC (by norm_num)
      _ = _ := by ring
  linarith only [hfirst, hsecond, hthird, hbound]

end SingletonTransfer.Palette
