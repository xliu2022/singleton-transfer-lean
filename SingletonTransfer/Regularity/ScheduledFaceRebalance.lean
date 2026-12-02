module

public import SingletonTransfer.Regularity.FixedEnergyFaceRebalance
public import SingletonTransfer.Regularity.ScheduledFaceBound
public import SingletonTransfer.Regularity.ActualCellTransport

/-!
# Rebalancing with arbitrary coarse/fine complexity schedules

Choose the source tolerance as a function of the complete coarse size
vector, before a common bound on either size vector is supplied.  A finite
box maximum then makes the class-order threshold uniform over both vectors
and their requested test counts.  No monotonicity of the test schedule is
required.  Actual face-partition refinement constructs the parent map used
by the recolouring theorem, and actual coarse volume remains an explicit
input rather than a consequence of a label-count bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

local instance (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

/-- An arbitrary two-vector schedule is uniformly bounded on a finite
size box, with a positive bound even when the schedule vanishes. -/
theorem exists_pair_schedule_bound {J : Type u} [Fintype J]
    (schedule : (J → ℕ) → (J → ℕ) → ℕ) (T : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ a b : J → ℕ,
      (∀ j, a j ≤ T) → (∀ j, b j ≤ T) → schedule a b ≤ N := by
  let N := max 1 (testScheduleBound (fun a => testScheduleBound (schedule a) T) T)
  refine ⟨N, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), ?_⟩
  intro a b ha hb
  exact ((testSchedule_le (schedule a) b hb).trans
    (testSchedule_le (fun a => testScheduleBound (schedule a) T) a ha)).trans
      (Nat.le_max_right _ _)

namespace FacePartition

/-- Actual refinement supplies a parent on the entire fine profile
alphabet.  The extension to unattained profiles uses an existing coarse
profile; on actual assignments it recovers the coarse profile exactly. -/
theorem Refines.exists_profile_parent
    {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
    {P Q : FacePartition k I V} (hQP : Q.Refines P) (e : Face k I) :
    ∃ parent : Q.Profile e → P.Profile e,
      ∀ x, P.profile e x = parent (Q.profile e x) := by
  let : Nonempty (P.Profile e) :=
    ⟨fun i => ⟨0, P.size_pos (KGraph.faceTuple e.val e.property i)⟩⟩
  obtain ⟨parent, hparent⟩ :=
    (Function.factorsThrough_iff (P.profile e)).mp (hQP.profile_factors e)
  exact ⟨parent, fun x => congrFun hparent x⟩

/-- Scheduled recolouring for actual face partitions, using raw actual
irregular assignment counts.  The source tolerance is chosen before the
size bound, while one class-order threshold handles every pair of size
vectors in the box and its possibly nonmonotone test request. -/
theorem exists_scheduled_face_colour_rebalance_counts
    (c k m : ℕ) (hc : 0 < c) (hk : 1 ≤ k) {ν : ℝ} (hν : 0 < ν)
    (γ ρcoarse : (Face (k - 1) (Fin m) → ℕ) → ℝ)
    (hγ : ∀ a, 0 < γ a) (hρcoarse : ∀ a, 0 < ρcoarse a)
    (r : (Face (k - 1) (Fin m) → ℕ) → (Face (k - 1) (Fin m) → ℕ) → ℕ) :
    ∃ δ : (Face (k - 1) (Fin m) → ℕ) → ℝ, (∀ a, 0 < δ a) ∧
      ∀ T : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P Q : FacePartition k (Fin m) V),
            (∀ X, P.size X ≤ T) → (∀ X, Q.size X ≤ T) → Q.Refines P →
            ∀ e : Face k (Fin m),
              (∀ p : P.Profile e, (P.cell e p).Nonempty →
                ρcoarse P.size * (n : ℝ) ^ k ≤ (P.cell e p).card) →
              ∀ f : LocalVertices V e.val → Fin c,
                (∀ j, ((irregularCellAssignments (Q.profile e) f
                    (fun _ => FaceTest (r P.size Q.size) e) (δ P.size) j).card : ℝ) ≤
                  δ P.size * (n : ℝ) ^ k) →
                (∀ j, Q.profileEnergy e (labelCell f j) - P.profileEnergy e (labelCell f j) ≤
                  (ν / ((c : ℝ) + 1)) ^ 2) →
                ∃ g : LocalVertices V e.val → Fin c,
                  (∀ p : P.Profile e, (P.cell e p).Nonempty → ∀ j,
                    RegularOn (labelCell g j) (P.cell e p) (FaceTest (r P.size Q.size) e)
                      (relativeDensity (labelCell f j) (P.cell e p)) (γ P.size)) ∧
                  ((changedLabels f g).card : ℝ) ≤ ν * (n : ℝ) ^ k := by
  have hbase (a : Face (k - 1) (Fin m) → ℕ) :=
    exists_weak_face_colour_rebalance_fixed_energy.{0, v, 0, 0}
      c k hc hk (hγ a) hν (hρcoarse a)
  choose δ hδ hparams using hbase
  refine ⟨δ, hδ, ?_⟩
  intro T
  choose ρfine _hρfine horders using fun a => hparams a (T ^ k)
  have horder (a b : Face (k - 1) (Fin m) → ℕ) := horders a (r a b) (Fin m)
  choose threshold _hthreshold hfinal using horder
  obtain ⟨N, hN, hbound⟩ := exists_pair_schedule_bound threshold T
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize P Q hP hQ hQP e hvolume f hbad hgap
  obtain ⟨parent, hrefine⟩ := hQP.exists_profile_parent e
  have horder' : threshold P.size Q.size ≤ n :=
    (hbound P.size Q.size hP hQ).trans hn
  have hlabels : Fintype.card (Q.Profile e) ≤ T ^ k := by
    convert Q.profile_card_le hQ e using 1
    exact congrArg (@Fintype.card (Q.Profile e)) (Subsingleton.elim _ _)
  have hstep := hfinal P.size Q.size n horder' V hsize e (P.Profile e) (Q.Profile e)
  have hstep' := hstep (P.profile e) (Q.profile e) parent hrefine
      hlabels
      (by simpa only [labelCell_profile] using hvolume)
      (by
        intro p
        simpa only [labelCell_profile] using Q.cell_isFaceTest_one (by omega) e p)
  obtain ⟨g, _hkeep, hregular, hedit⟩ := hstep' f hbad hgap
  refine ⟨g, ?_, hedit⟩
  simpa only [labelCell_profile] using hregular

/-- The same scheduled theorem with the existing normalized face-partition
`badMass` input.  This form accepts the weak regularity output of the
two-scale construction directly, and converts it to actual counts using
the equal-class identity before applying the recolouring construction. -/
theorem exists_scheduled_face_colour_rebalance
    (c k m : ℕ) (hc : 0 < c) (hk : 1 ≤ k) {ν : ℝ} (hν : 0 < ν)
    (γ ρcoarse : (Face (k - 1) (Fin m) → ℕ) → ℝ)
    (hγ : ∀ a, 0 < γ a) (hρcoarse : ∀ a, 0 < ρcoarse a)
    (r : (Face (k - 1) (Fin m) → ℕ) → (Face (k - 1) (Fin m) → ℕ) → ℕ) :
    ∃ δ : (Face (k - 1) (Fin m) → ℕ) → ℝ, (∀ a, 0 < δ a) ∧
      ∀ T : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P Q : FacePartition k (Fin m) V),
            (∀ X, P.size X ≤ T) → (∀ X, Q.size X ≤ T) → Q.Refines P →
            ∀ e : Face k (Fin m),
              (∀ p : P.Profile e, (P.cell e p).Nonempty →
                ρcoarse P.size * (n : ℝ) ^ k ≤ (P.cell e p).card) →
              ∀ f : LocalVertices V e.val → Fin c,
                (∀ j, Q.badMass e (labelCell f j) (r P.size Q.size) (δ P.size) ≤ δ P.size) →
                (∀ j, Q.profileEnergy e (labelCell f j) - P.profileEnergy e (labelCell f j) ≤
                  (ν / ((c : ℝ) + 1)) ^ 2) →
                ∃ g : LocalVertices V e.val → Fin c,
                  (∀ p : P.Profile e, (P.cell e p).Nonempty → ∀ j,
                    RegularOn (labelCell g j) (P.cell e p) (FaceTest (r P.size Q.size) e)
                      (relativeDensity (labelCell f j) (P.cell e p)) (γ P.size)) ∧
                  ((changedLabels f g).card : ℝ) ≤ ν * (n : ℝ) ^ k := by
  obtain ⟨δ, hδ, hparams⟩ := exists_scheduled_face_colour_rebalance_counts.{v}
    c k m hc hk hν γ ρcoarse hγ hρcoarse r
  refine ⟨δ, hδ, ?_⟩
  intro T
  obtain ⟨N, hN, hfinal⟩ := hparams T
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize P Q hP hQ hQP e hvolume f hbad hgap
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
  exact hfinal n hn V hsize P Q hP hQ hQP e hvolume f hcounts hgap

end FacePartition

end SingletonTransfer.Regularity
