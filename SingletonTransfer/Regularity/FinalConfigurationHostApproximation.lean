module

public import SingletonTransfer.Regularity.JointHostColourApproximation
public import SingletonTransfer.Regularity.LowerErrorBudget
public import SingletonTransfer.Regularity.CommonFaceTestCounts

/-!
# Host colour approximation robust to later final configurations

A finite set of permitted completions may depend on the actual coarse
size vector. Its positive error minimum and its test-count maximum are
chosen pointwise before the source-tolerance schedule, the common size
bound, and the vertex-class threshold. The same actual coarse and fine
partitions and the same recolouring then meet every permitted completion.

The permitted completions need not form an interval or satisfy a
monotonicity condition. The first theorem also allows an empty permitted
set. The bounded-vector version permits the final vector to be selected
after the actual partitions and recolouring have been constructed.

This does not construct a multirank completion or prove a bound on its
parameters. A finite set of possible completions, or its bound depending
only on the coarse size vector, must be prescribed in advance.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators

universe v w

attribute [local instance] Classical.propDecidable

local instance finalConfigurationHostFinDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

/-- One actual approximation works simultaneously for every permitted
final configuration. Both the error and the test count are evaluated at
the chosen configuration. No choice of a configuration is required before
the actual partitions and colour family are constructed. -/
theorem exists_host_colour_regular_approximation_for_final_configurations
    (c k m : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hk : 1 ≤ k)
    {ν : ℝ} (hν : 0 < ν)
    (Z : Type w)
    (allowed : (Face (k - 1) (Fin m) → ℕ) → Finset Z)
    (γ : (Face (k - 1) (Fin m) → ℕ) → Z → ℝ)
    (hγ : ∀ b z, z ∈ allowed b → 0 < γ b z)
    (r : (Face (k - 1) (Fin m) → ℕ) →
      (Face (k - 1) (Fin m) → ℕ) → Z → ℕ)
    (hr : ∀ b d z, z ∈ allowed b → 1 ≤ r b d z) :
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
                (max 1 ((allowed P.size).sup (r P.size Q.size)))
                (δ P.size) < δ P.size) ∧
              Q.familyEnergy (fun j e => labelCell (f e) j) -
                P.familyEnergy (fun j e => labelCell (f e) j) ≤
                  (ν / (2 * ((c : ℝ) + 1))) ^ 2 ∧
              (∀ z, z ∈ allowed P.size →
                ∀ (e : Face k (Fin m)) (p : P.Profile e) (j : Fin c),
                  RegularOn (labelCell (g e) j) (P.cell e p)
                    (FacePartition.FaceTest (r P.size Q.size z) e)
                    (relativeDensity (labelCell (g e) j) (P.cell e p))
                    (γ P.size z)) ∧
              (∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ ν * (n : ℝ) ^ k) := by
  let γ₀ (b : Face (k - 1) (Fin m) → ℕ) : ℝ :=
    finiteLowerBound (fun z : ↥(allowed b) => γ b z.val)
  have hγ₀ (b : Face (k - 1) (Fin m) → ℕ) : 0 < γ₀ b :=
    finiteLowerBound_pos _ (fun z => hγ b z.val z.property)
  let r₀ (b d : Face (k - 1) (Fin m) → ℕ) : ℕ :=
    max 1 ((allowed b).sup (r b d))
  have hr₀ (b d : Face (k - 1) (Fin m) → ℕ) : 1 ≤ r₀ b d :=
    Nat.le_max_left _ _
  obtain ⟨δ, hδ, T, hT, N, hN, h⟩ :=
    exists_host_colour_regular_approximation_bound.{v}
      c k m a hc hk hν γ₀ hγ₀ r₀ hr₀
  refine ⟨δ, hδ, T, hT, N, hN, ?_⟩
  intro n hn V instV hsize P₀ f
  obtain ⟨P, Q, g, hP₀, hQ₀, hQP, hP, hQ, hweak, hgap, hreg, hedit⟩ :=
    h n hn V hsize P₀ f
  refine ⟨P, Q, g, hP₀, hQ₀, hQP, hP, hQ, hweak, hgap, ?_, hedit⟩
  intro z hz e p j
  have hrle : r P.size Q.size z ≤ r₀ P.size Q.size :=
    (Finset.le_sup (f := r P.size Q.size) hz).trans (Nat.le_max_right _ _)
  have hγle : γ₀ P.size ≤ γ P.size z :=
    finiteLowerBound_le (fun z : ↥(allowed P.size) => γ P.size z.val) ⟨z, hz⟩
  exact (FacePartition.regularOn_faceTest_of_le (hreg e p j)
    (hr P.size Q.size z hz) hrle).mono_error hγle

/-- An arbitrary whole final parameter vector may be chosen afterwards
inside its prescribed coarse-dependent finite box. The same output meets
the final-vector error and test schedules for every vector in that box.
The box bound is fixed before the source schedule and before the host. -/
theorem exists_host_colour_regular_approximation_for_bounded_final_vectors
    (c k m : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hk : 1 ≤ k)
    {ν : ℝ} (hν : 0 < ν)
    (J : Type w) [Fintype J]
    (B : (Face (k - 1) (Fin m) → ℕ) → ℕ)
    (γ : (Face (k - 1) (Fin m) → ℕ) → (J → ℕ) → ℝ)
    (hγ : ∀ b z, 0 < γ b z)
    (r : (Face (k - 1) (Fin m) → ℕ) →
      (Face (k - 1) (Fin m) → ℕ) → (J → ℕ) → ℕ)
    (hr : ∀ b d z, 1 ≤ r b d z) :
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
                (max 1 (testScheduleBound (r P.size Q.size) (B P.size)))
                (δ P.size) < δ P.size) ∧
              Q.familyEnergy (fun j e => labelCell (f e) j) -
                P.familyEnergy (fun j e => labelCell (f e) j) ≤
                  (ν / (2 * ((c : ℝ) + 1))) ^ 2 ∧
              (∀ z : J → ℕ, (∀ i, z i ≤ B P.size) →
                ∀ (e : Face k (Fin m)) (p : P.Profile e) (j : Fin c),
                  RegularOn (labelCell (g e) j) (P.cell e p)
                    (FacePartition.FaceTest (r P.size Q.size z) e)
                    (relativeDensity (labelCell (g e) j) (P.cell e p))
                    (γ P.size z)) ∧
              (∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ ν * (n : ℝ) ^ k) := by
  let γ₀ (b : Face (k - 1) (Fin m) → ℕ) : ℝ := lowerErrorEnvelope (γ b) (B b)
  have hγ₀ (b : Face (k - 1) (Fin m) → ℕ) : 0 < γ₀ b :=
    lowerErrorEnvelope_pos (γ b) (hγ b) (B b)
  let r₀ (b d : Face (k - 1) (Fin m) → ℕ) : ℕ :=
    max 1 (testScheduleBound (r b d) (B b))
  have hr₀ (b d : Face (k - 1) (Fin m) → ℕ) : 1 ≤ r₀ b d :=
    Nat.le_max_left _ _
  obtain ⟨δ, hδ, T, hT, N, hN, h⟩ :=
    exists_host_colour_regular_approximation_bound.{v}
      c k m a hc hk hν γ₀ hγ₀ r₀ hr₀
  refine ⟨δ, hδ, T, hT, N, hN, ?_⟩
  intro n hn V instV hsize P₀ f
  obtain ⟨P, Q, g, hP₀, hQ₀, hQP, hP, hQ, hweak, hgap, hreg, hedit⟩ :=
    h n hn V hsize P₀ f
  refine ⟨P, Q, g, hP₀, hQ₀, hQP, hP, hQ, hweak, hgap, ?_, hedit⟩
  intro z hz e p j
  have hrle : r P.size Q.size z ≤ r₀ P.size Q.size :=
    (testSchedule_le (r P.size Q.size) z hz).trans (Nat.le_max_right _ _)
  have hγle : γ₀ P.size ≤ γ P.size z := lowerErrorEnvelope_le (γ P.size) z hz
  exact (FacePartition.regularOn_faceTest_of_le (hreg e p j)
    (hr P.size Q.size z) hrle).mono_error hγle

end SingletonTransfer.Regularity.ComplexPartition
