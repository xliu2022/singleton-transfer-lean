module

public import SingletonTransfer.Regularity.AmplifiedCountingTelescope
public import SingletonTransfer.Regularity.CommonFaceTestCounts
public import SingletonTransfer.Regularity.StrongTopCounting

/-!
Kernel checks for positive test padding, finite simultaneous counts, and
the empty top layer. The nullary zero-test example records why padding
requires a positive source count.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.LocalVertices
open SingletonTransfer.Regularity.PartiteComplex

namespace Phase22TopCountingChecks

attribute [local instance] Classical.propDecidable

local instance (n : ℕ) : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)

-- 1. The empty top layer still allows a strictly positive error choice.
example {dmin : ℝ} (hdmin : 0 < dmin) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : Fin 0 → ℝ,
      2 * ((∅ : Finset (Fin 0)).card : ℝ) * ε ≤
        (∏ j ∈ (∅ : Finset (Fin 0)), d j) / 4 := by
  obtain ⟨ε, hε, h⟩ := exists_positive_top_amplification_budget
    (∅ : Finset (Fin 0)) hdmin
  exact ⟨ε, hε, fun d => h d (by simp)⟩

-- 2. An empty family of density scales has a common positive test bound.
example {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ q : Fin 0 → ℕ, ∀ j,
      0 < q j ∧ q j ≤ Q ∧
        (ε ^ 2 / 4) / (q j : ℝ) + ((q j : ℝ) - 1) ≤ ε := by
  simpa using exists_bounded_union_amplification_counts hε
    (fun _ : Fin 0 => (1 : ℝ)) (fun _ => by norm_num)

-- 3. One top tolerance precedes even the size of the later density family.
example {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ μ : Fin n → ℝ,
      (∀ j, 0 < μ j) → ∃ Q : ℕ, 0 < Q ∧ ∃ q : Fin n → ℕ, ∀ j,
        0 < q j ∧ q j ≤ Q ∧
          δ / (q j : ℝ) + ((q j : ℝ) - 1) * (μ j) ^ 2 ≤ ε * μ j := by
  obtain ⟨δ, hδ, h⟩ := exists_top_tolerance_for_finite_amplification hε
  exact ⟨δ, hδ, fun n μ hμ => h (Fin n) μ hμ⟩

private def nullFace : Face 0 (Fin 1) := ⟨∅, rfl⟩
private abbrev NullV (_i : Fin 1) := Fin 2

-- 4. Positive padding includes the nullary face.
example (B : Finset (LocalVertices NullV nullFace.val))
    (hB : FacePartition.FaceTest 1 nullFace B) :
    FacePartition.FaceTest 7 nullFace B :=
  hB.mono_count (by norm_num) (by norm_num)

-- 5. A zero-test nullary union is empty, whereas a positive nullary
-- union contains its unique assignment. Hence positivity is essential.
example : FacePartition.FaceTest (V := NullV) 0 nullFace ∅ ∧
    ¬ FacePartition.FaceTest (V := NullV) 1 nullFace ∅ := by
  constructor
  · refine ⟨fun _ _ => ∅, ?_⟩
    ext a
    simp [FacePartition.mem_witnessUnion]
  · rintro ⟨S, hS⟩
    let a : LocalVertices NullV nullFace.val := fun i =>
      False.elim (Finset.notMem_empty i.val i.property)
    have ha : a ∈ FacePartition.witnessUnion S nullFace := by
      apply (FacePartition.mem_witnessUnion S nullFace a).mpr
      exact ⟨0, fun i => Fin.elim0 i⟩
    rw [hS] at ha
    exact Finset.notMem_empty a ha

-- 6. With no top constraints, the top-product discrepancy is exactly zero.
example {I : Type} [DecidableEq I] [Fintype I] {V : I → Type}
    [∀ i, Fintype (V i)]
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (L : Finset (Finset I)) (d : Finset I → ℝ) :
    |((globalDomain R (L ∪ ∅)).card : ℝ) -
      (∏ X ∈ (∅ : Finset (Finset I)), d X) * (globalDomain R L).card| = 0 := by
  simp

-- 7. The actual strong endpoint chooses δ before all lower densities,
-- then η,Q before the common class order and actual relations. Isolated
-- coordinates remain in the full exponent of m.
example {I : Type} [LinearOrder I] [Fintype I]
    (L T : Finset (Finset I)) {k : ℕ} (hk : 0 < k)
    (hpos : ∀ Y ∈ L, 0 < Y.card) (hclosed : DownClosed L)
    (hL : ∀ Y ∈ L, Y.card < k) (hT : ∀ X ∈ T, X.card = k)
    (hfaces : ∀ X ∈ T, ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ L)
    {dmin : ℝ} (hdmin : 0 < dmin) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ dlow : Finset I → ℝ,
      (∀ Y ∈ L, dlow Y ∈ Set.Ioc (0 : ℝ) 1) →
      ∃ η : ℝ, 0 < η ∧ ∃ Q : ℕ, 0 < Q ∧ ∀ m : ℕ, 0 < m →
        ∀ (R : ∀ Y : Finset I, Finset (LocalVertices (fun _ : I => Fin m) Y))
          (dtop : Finset I → ℝ),
          (∀ X ∈ T, dtop X ∈ Set.Icc dmin 1) →
          (∀ Y ∈ L, RegularOn (R Y) (lowerDomain R Y)
            (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (dlow Y) η) →
          (∀ X ∈ T, RegularOn (R X) (lowerDomain R X)
            (FacePartition.FaceTest Q (⟨X, rfl⟩ : Face X.card I)) (dtop X) δ) →
          (1 / 2 : ℝ) * dmin ^ T.card * (∏ Y ∈ L, dlow Y) *
              (m : ℝ) ^ Fintype.card I ≤ (globalDomain R (L ∪ T)).card := by
  obtain ⟨δ, hδ, h⟩ := exists_top_tolerance_for_strong_counting
    L T hk hpos hclosed hL hT hfaces hdmin
  refine ⟨δ, hδ, fun dlow hdlow => ?_⟩
  obtain ⟨η, hη, Q, hQ, hcount⟩ := h dlow hdlow
  refine ⟨η, hη, Q, hQ, ?_⟩
  intro m hm R dtop hdtop hlowreg htopreg
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hc := (hcount (fun _ : I => Fin m) R dtop hdtop hlowreg htopreg).2.1
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hc

end Phase22TopCountingChecks
