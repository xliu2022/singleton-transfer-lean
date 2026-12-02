module

public import SingletonTransfer.Regularity.VolumeFreeFaceRebalance
public import SingletonTransfer.Regularity.ScheduledFaceRebalance
public import SingletonTransfer.Regularity.ComplexCountingTests

/-!
# Scheduled actual-density rebalancing without coarse-volume assumptions

The coarse size vector bounds the full coarse profile alphabet.  Use this
bound when choosing the source tolerance, before any fine-size bound is
given.  The resulting recolouring handles small coarse cells internally.
A finite box maximum gives one class-order threshold for every bounded
coarse/fine pair, including arbitrary nonmonotone positive test schedules.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

local instance (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

/-- The full profile alphabet is bounded by a function of the actual
coarse size vector alone.  Empty profile slots remain included. -/
theorem profile_card_le_max_size_pow
    {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
    (P : FacePartition k I V) (e : Face k I) :
    Fintype.card (P.Profile e) ≤ (Finset.univ.sup P.size) ^ k := by
  have ht (X : Face (k - 1) I) : P.size X ≤ Finset.univ.sup P.size :=
    Finset.le_sup (Finset.mem_univ X)
  convert P.profile_card_le ht e using 1
  exact congrArg (@Fintype.card (P.Profile e)) (Subsingleton.elim _ _)

/-- Raw-count version of scheduled volume-free recolouring.  The energy
tolerance is fixed before the coarse size vector, and the positive source
tolerance at that vector precedes the common fine-size bound. -/
theorem exists_volume_free_scheduled_face_colour_rebalance_counts
    (c k m : ℕ) (hc : 0 < c) (hk : 1 ≤ k) {ν : ℝ} (hν : 0 < ν)
    (γ : (Face (k - 1) (Fin m) → ℕ) → ℝ) (hγ : ∀ a, 0 < γ a)
    (r : (Face (k - 1) (Fin m) → ℕ) → (Face (k - 1) (Fin m) → ℕ) → ℕ)
    (hr : ∀ a b, 1 ≤ r a b) :
    ∃ δ : (Face (k - 1) (Fin m) → ℕ) → ℝ, (∀ a, 0 < δ a) ∧
      ∀ T : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P Q : FacePartition k (Fin m) V),
            (∀ X, P.size X ≤ T) → (∀ X, Q.size X ≤ T) → Q.Refines P →
            ∀ (e : Face k (Fin m)) (f : LocalVertices V e.val → Fin c),
              (∀ j, ((irregularCellAssignments (Q.profile e) f
                  (fun _ => FaceTest (r P.size Q.size) e) (δ P.size) j).card : ℝ) ≤
                δ P.size * (n : ℝ) ^ k) →
              (∀ j, Q.profileEnergy e (labelCell f j) - P.profileEnergy e (labelCell f j) ≤
                (ν / (2 * ((c : ℝ) + 1))) ^ 2) →
              ∃ g : LocalVertices V e.val → Fin c,
                (∀ p : P.Profile e, (P.cell e p).Nonempty → ∀ j,
                  RegularOn (labelCell g j) (P.cell e p) (FaceTest (r P.size Q.size) e)
                    (relativeDensity (labelCell g j) (P.cell e p)) (γ P.size)) ∧
                ((changedLabels f g).card : ℝ) ≤ ν * (n : ℝ) ^ k := by
  let H (a : Face (k - 1) (Fin m) → ℕ) := (Finset.univ.sup a) ^ k
  have hbase (a : Face (k - 1) (Fin m) → ℕ) :=
    exists_volume_free_face_colour_rebalance.{0, v, 0, 0}
      c k (H a) hc hk (hγ a) hν
  choose δ hδ hparams using hbase
  refine ⟨δ, hδ, ?_⟩
  intro T
  have horder (a b : Face (k - 1) (Fin m) → ℕ) :=
    hparams a (T ^ k) (r a b) (Fin m)
  choose threshold _hthreshold hfinal using horder
  obtain ⟨N, hN, hbound⟩ := exists_pair_schedule_bound threshold T
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize P Q hP hQ hQP e f hbad hgap
  obtain ⟨parent, hrefine⟩ := hQP.exists_profile_parent e
  have horder' : threshold P.size Q.size ≤ n :=
    (hbound P.size Q.size hP hQ).trans hn
  have hcoarseLabels : Fintype.card (P.Profile e) ≤ H P.size :=
    P.profile_card_le_max_size_pow e
  have hfineLabels : Fintype.card (Q.Profile e) ≤ T ^ k := by
    convert Q.profile_card_le hQ e using 1
    exact congrArg (@Fintype.card (Q.Profile e)) (Subsingleton.elim _ _)
  have hstep := hfinal P.size Q.size n horder' V hsize e (P.Profile e) (Q.Profile e)
  have hstep' := hstep (P.profile e) (Q.profile e) parent hrefine
    hcoarseLabels hfineLabels
    (by
      intro p
      simpa only [labelCell_profile] using Q.cell_isFaceTest_one (by omega) e p)
    (by
      intro p _
      have htest := (P.cell_isFaceTest_one (by omega) e p).of_one
        (lt_of_lt_of_le Nat.zero_lt_one (hr P.size Q.size))
      simpa only [labelCell_profile] using htest)
  obtain ⟨g, hregular, hedit⟩ := hstep' f hbad hgap
  refine ⟨g, ?_, hedit⟩
  simpa only [labelCell_profile] using hregular

/-- The normalized `badMass` form directly accepts an actual bounded
coarse/fine pair from two-scale regularity.  Every nonempty coarse cell is
regular at the new colour's own density.  No coarse-volume lower bound,
test-count monotonicity, or separately chosen compatible recolouring is
assumed. -/
theorem exists_volume_free_scheduled_face_colour_rebalance
    (c k m : ℕ) (hc : 0 < c) (hk : 1 ≤ k) {ν : ℝ} (hν : 0 < ν)
    (γ : (Face (k - 1) (Fin m) → ℕ) → ℝ) (hγ : ∀ a, 0 < γ a)
    (r : (Face (k - 1) (Fin m) → ℕ) → (Face (k - 1) (Fin m) → ℕ) → ℕ)
    (hr : ∀ a b, 1 ≤ r a b) :
    ∃ δ : (Face (k - 1) (Fin m) → ℕ) → ℝ, (∀ a, 0 < δ a) ∧
      ∀ T : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P Q : FacePartition k (Fin m) V),
            (∀ X, P.size X ≤ T) → (∀ X, Q.size X ≤ T) → Q.Refines P →
            ∀ (e : Face k (Fin m)) (f : LocalVertices V e.val → Fin c),
              (∀ j, Q.badMass e (labelCell f j) (r P.size Q.size) (δ P.size) ≤ δ P.size) →
              (∀ j, Q.profileEnergy e (labelCell f j) - P.profileEnergy e (labelCell f j) ≤
                (ν / (2 * ((c : ℝ) + 1))) ^ 2) →
              ∃ g : LocalVertices V e.val → Fin c,
                (∀ p : P.Profile e, (P.cell e p).Nonempty → ∀ j,
                  RegularOn (labelCell g j) (P.cell e p) (FaceTest (r P.size Q.size) e)
                    (relativeDensity (labelCell g j) (P.cell e p)) (γ P.size)) ∧
                ((changedLabels f g).card : ℝ) ≤ ν * (n : ℝ) ^ k := by
  obtain ⟨δ, hδ, hparams⟩ := exists_volume_free_scheduled_face_colour_rebalance_counts.{v}
    c k m hc hk hν γ hγ r hr
  refine ⟨δ, hδ, ?_⟩
  intro T
  obtain ⟨N, hN, hfinal⟩ := hparams T
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize P Q hP hQ hQP e f hbad hgap
  have hcardX : Fintype.card (LocalVertices V e.val) = n ^ k := by
    simpa only [e.property] using LocalVertices.card_eq_pow hsize e.val
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  have hcounts (j : Fin c) :
      ((irregularCellAssignments (Q.profile e) f
        (fun _ => FaceTest (r P.size Q.size) e) (δ P.size) j).card : ℝ) ≤
          δ P.size * (n : ℝ) ^ k := by
    have h := hbad j
    rw [badMass_eq_irregularAssignments_card_div, hcardX, Nat.cast_pow] at h
    apply (div_le_iff₀ (pow_pos hnpos k)).mp
    simpa only [irregularCellAssignments, irregularAssignments] using h
  exact hfinal n hn V hsize P Q hP hQ hQP e f hcounts hgap

end SingletonTransfer.Regularity.FacePartition
