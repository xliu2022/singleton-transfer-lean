module

public import SingletonTransfer.Regularity.JointHostColourApproximation
public import SingletonTransfer.Regularity.ChangedSourceFamilyEnergy
public import SingletonTransfer.Regularity.WeakRegularityEdits

/-!
# Source stability of the actual joint host approximation

The phase-28 construction retains weak regularity and a small raw energy
gap for its original source. Here the actual edit bounds explicitly supply
the corresponding, weaker statements for the recoloured source on the same
partitions. The original energy tolerance is not silently reused.

The new-source family gap pays eight times the sum of the actual edited
fractions. Its weak fine regularity holds at every error whose cubic edit
budget dominates the construction's edit fraction and whose half-error
dominates the original weak source tolerance.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators

universe v

attribute [local instance] Classical.propDecidable

local instance sourceStabilityFinDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

/-- The same actual host approximation has explicit new-source energy
and weak-regularity guarantees, with their editing losses fully included. -/
theorem exists_host_colour_regular_approximation_with_source_stability
    (c k m : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hk : 1 ≤ k)
    {ν : ℝ} (hν : 0 < ν)
    (γ : (Face (k - 1) (Fin m) → ℕ) → ℝ) (hγ : ∀ b, 0 < γ b)
    (r : (Face (k - 1) (Fin m) → ℕ) → (Face (k - 1) (Fin m) → ℕ) → ℕ)
    (hr : ∀ b d, 1 ≤ r b d) :
    ∃ δ : (Face (k - 1) (Fin m) → ℕ) → ℝ, (∀ b, 0 < δ b) ∧
      ∃ T : ℕ, 0 < T ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P₀ : Labeling V (k - 1) a)
            (f : ∀ e : Face k (Fin m), LocalVertices V e.val → Fin c),
            ∃ (P Q : FacePartition k (Fin m) V)
              (g : ∀ e : Face k (Fin m), LocalVertices V e.val → Fin c),
              P.CapturesHierarchy P₀ ∧ Q.CapturesHierarchy P₀ ∧ Q.Refines P ∧
              (∀ X, P.size X ≤ T) ∧ (∀ X, Q.size X ≤ T) ∧
              (∀ j e, Q.badMass e (labelCell (f e) j)
                (r P.size Q.size) (δ P.size) < δ P.size) ∧
              Q.familyEnergy (fun j e => labelCell (f e) j) -
                P.familyEnergy (fun j e => labelCell (f e) j) ≤
                  (ν / (2 * ((c : ℝ) + 1))) ^ 2 ∧
              (∀ (e : Face k (Fin m)) (p : P.Profile e) (j : Fin c),
                RegularOn (labelCell (g e) j) (P.cell e p)
                  (FacePartition.FaceTest (r P.size Q.size) e)
                  (relativeDensity (labelCell (g e) j) (P.cell e p)) (γ P.size)) ∧
              (∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ ν * (n : ℝ) ^ k) ∧
              FacePartition.colourEditMass f g ≤ Fintype.card (Face k (Fin m)) * ν ∧
              Q.familyEnergy (fun j e => labelCell (g e) j) -
                P.familyEnergy (fun j e => labelCell (g e) j) ≤
                  (ν / (2 * ((c : ℝ) + 1))) ^ 2 +
                    8 * (Fintype.card (Face k (Fin m)) : ℝ) * ν ∧
              (∀ ε : ℝ, 0 < ε → δ P.size ≤ ε / 2 →
                ν ≤ ε ^ 3 / (4 * (ε + 1)) →
                ∀ j e, Q.badMass e (labelCell (g e) j) (r P.size Q.size) ε ≤ ε) := by
  obtain ⟨δ, hδ, T, hT, N, hN, hhost⟩ :=
    exists_host_colour_regular_approximation_bound.{v}
      c k m a hc hk hν γ hγ r hr
  refine ⟨δ, hδ, T, hT, N, hN, ?_⟩
  intro n hn V instV hsize P₀ f
  obtain ⟨P, Q, g, hP₀, hQ₀, hQP, hP, hQ, hweak, hgap, hreg, hedit⟩ :=
    hhost n hn V hsize P₀ f
  have hfrac (e : Face k (Fin m)) :
      ((changedLabels (f e) (g e)).card : ℝ) /
        Fintype.card (LocalVertices V e.val) ≤ ν := by
    have hcard : (Fintype.card (LocalVertices V e.val) : ℝ) = (n : ℝ) ^ k := by
      rw [LocalVertices.card_eq_pow hsize, e.property, Nat.cast_pow]
    have hpos : 0 < (n : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (hN.trans_le hn)) _
    rw [hcard]
    exact (div_le_iff₀ hpos).mpr (hedit e)
  have hmass : FacePartition.colourEditMass f g ≤ Fintype.card (Face k (Fin m)) * ν := by
    calc
      _ ≤ ∑ _e : Face k (Fin m), ν := Finset.sum_le_sum (fun e _ => hfrac e)
      _ = _ := by simp
  refine ⟨P, Q, g, hP₀, hQ₀, hQP, hP, hQ, hweak, hgap, hreg, hedit, hmass, ?_, ?_⟩
  · have h := P.familyEnergy_gap_colour_edit_le Q f g
    have hscale := mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 8)
    nlinarith
  · intro ε hε hδε hνbudget j e
    apply Q.badMass_colour_edit_le_of_cubic_budget e (f e) (g e) j (r P.size Q.size) hε
    · exact (Q.badMass_mono_error e (labelCell (f e) j) (r P.size Q.size) hδε).trans
        ((hweak j e).le.trans hδε)
    · exact (hfrac e).trans hνbudget

end SingletonTransfer.Regularity.ComplexPartition
