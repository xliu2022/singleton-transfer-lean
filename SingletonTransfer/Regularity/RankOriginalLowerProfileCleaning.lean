module

public import SingletonTransfer.Regularity.RankOriginalProfileCleaning
public import SingletonTransfer.Regularity.ProfileSectionAverages
public import SingletonTransfer.Regularity.ProfileRankExtension

/-!
# One common lower profile with few bad original-source top sections

A local full profile splits into its lower profile and independent labels
on the codimension-one faces. Averaging the bad top-section fraction over
all lower profiles recovers the full bad-profile fraction exactly. The
actual source edit budget therefore selects one global lower profile and
one index subset with simultaneous constituent control, without any factor
from the hierarchy alphabets or the source colour count.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex FacePartition Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {a : ℕ → ℕ} {r c q n : ℕ}

/-- The actual top-label sections with an irregular original source
colour, above the specified common lower profile on this local face. -/
def sourceIrregularTopSections (P : Labeling V (r + 1) a)
    (f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin c)
    (q : ℕ) (ε : ℝ) (e : Face (r + 2) I) (p : Profile e.val r a) :
    Finset (Face (r + 1) e.val → Fin (a (r + 1))) :=
  ProfileSampling.badSections (profileRankEquiv (I := e.val) (r := r) (a := a)).symm
    (sourceIrregularProfiles P f q ε e) p

@[simp] theorem mem_sourceIrregularTopSections (P : Labeling V (r + 1) a)
    (f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin c)
    (q : ℕ) (ε : ℝ) (e : Face (r + 2) I) (p : Profile e.val r a)
    (χ : Face (r + 1) e.val → Fin (a (r + 1))) :
    χ ∈ sourceIrregularTopSections P f q ε e p ↔
      extendProfile p χ ∈ sourceIrregularProfiles P f q ε e := by
  simp only [sourceIrregularTopSections, ProfileSampling.mem_badSections,
    profileRankEquiv_symm_apply]

/-- Outside the single all-colour bad event, every original source colour
is regular at its own actual density on the same extended-profile cell. -/
theorem not_mem_sourceIrregularTopSections_iff (P : Labeling V (r + 1) a)
    (f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin c)
    (q : ℕ) (ε : ℝ) (e : Face (r + 2) I) (p : Profile e.val r a)
    (χ : Face (r + 1) e.val → Fin (a (r + 1))) :
    χ ∉ sourceIrregularTopSections P f q ε e p ↔ ∀ j : Fin c,
      RegularOn (labelCell (f e) j)
        (labelCell (ofAssignment (P.restrict e.val)) (extendProfile p χ)) (FaceTest q e)
        (relativeDensity (labelCell (f e) j)
          (labelCell (ofAssignment (P.restrict e.val)) (extendProfile p χ))) ε := by
  simp only [mem_sourceIrregularTopSections, sourceIrregularProfiles,
    Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]

/-- Exact cancellation of all alphabet factors when a lower profile is
chosen uniformly and its top sections are counted uniformly. -/
theorem average_sourceIrregularTopSections_fraction (P : Labeling V (r + 1) a)
    (f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin c)
    (q : ℕ) (ε : ℝ) (e : Face (r + 2) I) :
    average (fun p : Profile e.val r a =>
      ProfileMass.fraction (sourceIrregularTopSections P f q ε e p)) =
        ProfileMass.fraction (sourceIrregularProfiles P f q ε e) :=
  ProfileSampling.average_badSections_fraction _ _

variable [∀ i, Nonempty (V i)]

/-- One actual global lower profile and one actual index subset have a
small bad original-source top-section fraction on every selected face.
The threshold is paid entirely by the original source-edit budget. -/
theorem RankSourceSuccess.exists_original_regular_lower_profile_subset
    (P : Labeling V (r + 1) a)
    (f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin c)
    {γ ν ε θ σ β : ℝ} {m : ℕ} (hs : RankSourceSuccess P f q γ ν n)
    (hbalance : BalancedProfiles P σ) (hσ : σ < 1)
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j)
    (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    (hγε : γ ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hbudget : γ + θ + θ / ε ≤ ε)
    (hm : r + 2 ≤ m) (hmI : m ≤ Fintype.card I)
    (hclean : (m.choose (r + 2) : ℝ) * (ν / (θ * (1 - σ))) < β) :
    ∃ p : Profile I r a, ∃ S : Finset I, S.card = m ∧
      ∀ e : Face (r + 2) I, e.val ⊆ S →
        ProfileMass.fraction
          (sourceIrregularTopSections P f q ε e (restrictProfile p e.val)) < β := by
  have halower : ∀ j ∈ Finset.Icc 1 r, 0 < a j := by
    intro j hj
    exact ha j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ r)⟩)
  apply exists_profile_subset_of_local_averages (k := r + 2) (s := r) (a := a) halower
    (fun e p => ProfileMass.fraction (sourceIrregularTopSections P f q ε e p))
    (fun _ _ => ProfileMass.fraction_nonneg _) hm hmI
  · simp only [average_sourceIrregularTopSections_fraction]
    simpa only [Face.card] using hs.total_original_bad_profile_fraction_le
      (k := r + 2) (c := c) (q := q) (n := n)
      P f hbalance hσ ha hn hsize hγε hε hθ hbudget
  · exact hclean

end SingletonTransfer.Regularity.ComplexPartition
