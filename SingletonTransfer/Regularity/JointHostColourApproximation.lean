module

public import SingletonTransfer.Regularity.HierarchyTwoScaleEnergy
public import SingletonTransfer.Regularity.VolumeFreeScheduledFaceRebalance

/-!
# A uniform single-rank host-colour approximation

Choose one source-tolerance schedule before constructing the bounded
coarse/fine pair, and then choose the class-order threshold uniformly over
the resulting finite size box. The same two actual face partitions capture
the initial hierarchy, retain the raw family-energy gap, and support one
new colour family regular on every coarse polyad at its own actual density.
No lower bound on the volume of a nonempty coarse polyad is assumed.

The requested error is evaluated at the actual coarse size vector. The
test count may be any positive, nonmonotone function of both actual size
vectors. The edit budget concerns the actual assignments of each face.
This is a single-rank conclusion: the lower hierarchy is retained, while
balanced or equitable lower layers and a multirank iteration are not
asserted. Source colours may change, including on small coarse polyads.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators

universe v

attribute [local instance] Classical.propDecidable

local instance (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

/-- One uniform construction simultaneously chooses a hierarchy-capturing
coarse/fine pair and an actual colour approximation regular on all coarse
polyads. The source tolerance precedes the partition-size bound, and the
class-order threshold precedes every actual vertex class, hierarchy, and
source colouring. The weak fine-cell specification and the raw energy gap
are retained for the same two partitions. -/
theorem exists_host_colour_regular_approximation_bound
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
              (∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ ν * (n : ℝ) ^ k) := by
  obtain ⟨δ, hδ, hscheduled⟩ :=
    FacePartition.exists_volume_free_scheduled_face_colour_rebalance.{v}
      c k m hc hk hν γ hγ r hr
  have henergy : 0 < (ν / (2 * ((c : ℝ) + 1))) ^ 2 :=
    sq_pos_of_pos (div_pos hν (by positivity))
  obtain ⟨T, hT, htwo⟩ := exists_hierarchy_two_scale_energy_bound.{0, v, 0}
    k (Fin m) a c r δ hδ henergy
  obtain ⟨N, hN, hfinal⟩ := hscheduled T
  refine ⟨δ, hδ, T, hT, N, hN, ?_⟩
  intro n hn V instV hsize P₀ f
  let : ∀ i, Nonempty (V i) := fun i => Fintype.card_pos_iff.mp (by
    rw [hsize i]
    exact hN.trans_le hn)
  let E : Fin c → ∀ e : Face k (Fin m), Finset (LocalVertices V e.val) :=
    fun j e => labelCell (f e) j
  obtain ⟨P, Q, hP₀, hQ₀, hQP, hP, hQ, hweak, hgap⟩ :=
    htwo V (Fin c) (by simp) P₀ E
  have hcolour (e : Face k (Fin m)) :=
    hfinal n hn V hsize P Q hP hQ hQP e (f e)
      (fun j => (hweak j e).le)
      (fun j => (hQP.profileEnergy_gap_le_family E j e).trans hgap)
  choose g hregular hedit using hcolour
  refine ⟨P, Q, g, hP₀, hQ₀, hQP, hP, hQ, hweak, hgap, ?_, hedit⟩
  intro e p j
  by_cases hp : (P.cell e p).Nonempty
  · exact hregular e p hp j
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp hp
    rw [hemp]
    intro B _ hB _
    have hBempty : B = ∅ := Finset.subset_empty.mp hB
    simp only [hBempty, relativeDensity_empty, sub_self, abs_zero]
    exact (hγ P.size).le

end SingletonTransfer.Regularity.ComplexPartition
