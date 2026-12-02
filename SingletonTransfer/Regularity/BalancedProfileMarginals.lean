module

public import SingletonTransfer.Regularity.BalancedProfileEdits
public import SingletonTransfer.Regularity.ComplexProfileSampling
public import SingletonTransfer.Regularity.AssignmentCylinderCounts

/-!
# Exact marginalization of balanced complete profiles

The independent ambient profiles restrict uniformly to each local profile
space. Summing actual global fibres over that restriction class counts
exactly the cylinder of the local fibre. Cancelling the positive number of
outside assignments therefore preserves the original relative balance error.
The local denominator is the number of local profiles, not the ambient one.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex Reduced.Sampling WeightedKernel

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {s : ℕ} {a : ℕ → ℕ}

/-- All extensions of one local independent profile have exactly its
uniform marginal mass among the ambient independent profiles. -/
theorem profile_restriction_fiber_fraction
    (ha : ∀ j ∈ Finset.Icc 1 s, 0 < a j) (X : Finset I) (p : Profile X s a) :
    ((labelCell (fun q : Profile I s a => restrictProfile q X) p).card : ℝ) /
        Fintype.card (Profile I s a) = 1 / Fintype.card (Profile X s a) := by
  have h := average_restrictProfile ha X (fun q => if q = p then (1 : ℝ) else 0)
  simpa only [average, Finset.sum_boole, labelCell, Finset.filter_eq',
    Finset.mem_univ, ite_true, Finset.card_singleton, Nat.cast_one] using h

variable {V : I → Type v} [∀ i, Fintype (V i)]

/-- The global assignments whose independent profiles restrict to `p`
are exactly the cylinder of the actual local fibre at `p`. -/
theorem profile_restriction_preimage_eq_cylinder (P : Labeling V s a)
    (X : Finset I) (p : Profile X s a) :
    ProfileMass.preimage (ofAssignment P) Finset.univ
        (labelCell (fun q : Profile I s a => restrictProfile q X) p) =
      LocalVertices.globalCylinder X (fiber (P.restrict X) p) := by
  ext x
  simp only [ProfileMass.mem_preimage, Finset.mem_univ, true_and, mem_labelCell,
    LocalVertices.mem_globalCylinder, mem_fiber, ofAssignment_restrict]

variable [∀ i, Nonempty (V i)]

/-- Global profile balance marginalizes with no loss in the relative error.
Nonempty outside vertex classes are essential for cancelling the outside
assignment factor. No local regularity or local volume hypothesis is used. -/
theorem BalancedProfiles.restrict {P : Labeling V s a} {σ : ℝ}
    (h : BalancedProfiles P σ) (ha : ∀ j ∈ Finset.Icc 1 s, 0 < a j)
    (X : Finset I) : BalancedProfiles (P.restrict X) σ := by
  intro p
  let B : Finset (Profile I s a) :=
    labelCell (fun q : Profile I s a => restrictProfile q X) p
  have hsum : (∑ q ∈ B, ((fiber P q).card : ℝ)) =
      (LocalVertices.globalCylinder X (fiber (P.restrict X) p)).card := by
    simpa only [profileMass_fiber_eq, B, profile_restriction_preimage_eq_cylinder] using
      ProfileMass.sum_cast_card_fiber_over (ofAssignment P) Finset.univ B
  have hfrac : (B.card : ℝ) / Fintype.card (Profile I s a) =
      1 / Fintype.card (Profile X s a) :=
    profile_restriction_fiber_fraction ha X p
  have hnominal : (B.card : ℝ) *
      ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) =
      ((Fintype.card (LocalVertices V X) : ℝ) / Fintype.card (Profile X s a)) *
        Fintype.card (LocalVertices V (Finset.univ \ X)) := by
    rw [LocalVertices.card_global_eq_mul (V := V) X, Nat.cast_mul]
    calc
      _ = ((Fintype.card (LocalVertices V X) : ℝ) *
          Fintype.card (LocalVertices V (Finset.univ \ X))) *
            ((B.card : ℝ) / Fintype.card (Profile I s a)) := by ring
      _ = _ := by rw [hfrac]; ring
  have hlower : (1 - σ) * ((B.card : ℝ) *
      ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a))) ≤
      (LocalVertices.globalCylinder X (fiber (P.restrict X) p)).card := by
    calc
      _ = ∑ _q ∈ B, (1 - σ) *
          ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ ∑ q ∈ B, ((fiber P q).card : ℝ) :=
        Finset.sum_le_sum (fun q _ => (h.bounds q).1)
      _ = _ := hsum
  have hupper : ((LocalVertices.globalCylinder X (fiber (P.restrict X) p)).card : ℝ) ≤
      (1 + σ) * ((B.card : ℝ) *
        ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a))) := by
    calc
      _ = ∑ q ∈ B, ((fiber P q).card : ℝ) := hsum.symm
      _ ≤ ∑ _q ∈ B, (1 + σ) *
          ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) :=
        Finset.sum_le_sum (fun q _ => (h.bounds q).2)
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  rw [hnominal, LocalVertices.card_globalCylinder, Nat.cast_mul, ← mul_assoc] at hlower hupper
  have houtside : (0 : ℝ) < Fintype.card (LocalVertices V (Finset.univ \ X)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hlo := (mul_le_mul_iff_left₀ houtside).mp hlower
  have hup := (mul_le_mul_iff_left₀ houtside).mp hupper
  simp only [LocalVertices, Fintype.card_eq_nat_card] at hlo hup ⊢
  apply abs_le.mpr
  constructor <;> nlinarith only [hlo, hup]

end SingletonTransfer.Regularity.ComplexPartition
