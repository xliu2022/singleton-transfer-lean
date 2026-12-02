module

public import SingletonTransfer.Regularity.RationalRankTwoSchedules
public import SingletonTransfer.Regularity.RationalFaceRegularityBounds
public import SingletonTransfer.Regularity.JointHostColourApproximation

/-! Actual host-color approximation at an executable rational forward
complexity. The final order threshold remains after the complexity bound. -/

@[expose] public section

namespace SingletonTransfer.Regularity.ComplexPartition
open scoped BigOperators
universe v

def rationalHostColourBound (c k m : ℕ) (a : ℕ → ℕ)
    (γ : (Face (k-1) (Fin m) → ℕ) → ℚ)
    (r : (Face (k-1) (Fin m) → ℕ) → (Face (k-1) (Fin m) → ℕ) → ℕ) (ν : ℚ) : ℕ :=
  rationalHierarchyTwoScaleBound k (Fin m) a c r
    (rationalVolumeFreeSourceSchedule c k m γ ν) ((ν/(2*((c : ℚ)+1)))^2)

theorem rationalHostColourBound_pos (c k m : ℕ) (a : ℕ → ℕ)
    (γ : (Face (k-1) (Fin m) → ℕ) → ℚ)
    (r : (Face (k-1) (Fin m) → ℕ) → (Face (k-1) (Fin m) → ℕ) → ℕ) (ν : ℚ) :
    0 < rationalHostColourBound c k m a γ r ν :=
  Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)

noncomputable section
attribute [local instance] Classical.propDecidable
local instance (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

theorem rational_host_colour_regular_approximation_bound
    (c k m : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hk : 1 ≤ k)
    {ν : ℚ} (hν : 0 < ν)
    (γ : (Face (k - 1) (Fin m) → ℕ) → ℚ) (hγ : ∀ b, 0 < γ b)
    (r : (Face (k - 1) (Fin m) → ℕ) → (Face (k - 1) (Fin m) → ℕ) → ℕ)
    (hr : ∀ b d, 1 ≤ r b d) :
    let δ := rationalVolumeFreeSourceSchedule c k m γ ν
    let T := rationalHostColourBound c k m a γ r ν
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P₀ : Labeling V (k - 1) a)
            (f : ∀ e : Face k (Fin m), LocalVertices V e.val → Fin c),
            ∃ (P Q : FacePartition k (Fin m) V)
              (g : ∀ e : Face k (Fin m), LocalVertices V e.val → Fin c),
              P.CapturesHierarchy P₀ ∧ Q.CapturesHierarchy P₀ ∧ Q.Refines P ∧
              (∀ X, P.size X ≤ T) ∧ (∀ X, Q.size X ≤ T) ∧
              (∀ j e, Q.badMass e (labelCell (f e) j)
                (r P.size Q.size) (δ P.size : ℝ) < (δ P.size : ℝ)) ∧
              Q.familyEnergy (fun j e => labelCell (f e) j) -
                P.familyEnergy (fun j e => labelCell (f e) j) ≤
                  ((ν : ℝ) / (2 * ((c : ℝ) + 1))) ^ 2 ∧
              (∀ (e : Face k (Fin m)) (p : P.Profile e) (j : Fin c),
                RegularOn (labelCell (g e) j) (P.cell e p)
                  (FacePartition.FaceTest (r P.size Q.size) e)
                  (relativeDensity (labelCell (g e) j) (P.cell e p)) (γ P.size : ℝ)) ∧
              (∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ (ν : ℝ) * (n : ℝ) ^ k) := by
  let δ := rationalVolumeFreeSourceSchedule c k m γ ν
  let T := rationalHostColourBound c k m a γ r ν
  have hδ : ∀ b, 0 < δ b := fun b => rationalVolumeFreeSourceSchedule_pos c k m γ hγ hν b
  obtain ⟨_hδreal,hscheduled⟩ :=
    FacePartition.explicit_volume_free_scheduled_face_colour_rebalance.{v}
      c k m hc hk (Rat.cast_pos.mpr hν) (fun b => (γ b : ℝ))
      (fun b => Rat.cast_pos.mpr (hγ b)) r hr
  have hδeq : (fun b => (δ b : ℝ)) =
      FacePartition.volumeFreeSourceSchedule c k m (fun b => (γ b : ℝ)) (ν : ℝ) :=
    funext (rationalVolumeFreeSourceSchedule_cast c k m γ ν)
  rw [← hδeq] at hscheduled
  have henergy : (0 : ℚ) < (ν/(2*((c : ℚ)+1)))^2 := by positivity
  have htwo := rationalHierarchyTwoScaleBound_spec.{0,v,0} k (Fin m) a c r δ hδ henergy
  obtain ⟨N,hN,hfinal⟩ := hscheduled T
  refine ⟨N,hN,?_⟩
  intro n hn V instV hsize P₀ f
  let : ∀ i, Nonempty (V i) := fun i => Fintype.card_pos_iff.mp (by
    rw [hsize i]
    exact hN.trans_le hn)
  let E : Fin c → ∀ e : Face k (Fin m), Finset (LocalVertices V e.val) :=
    fun j e => labelCell (f e) j
  obtain ⟨P, Q, hP₀, hQ₀, hQP, hP, hQ, hweak, hgap⟩ :=
    htwo V (Fin c) (by simp) P₀ E
  have hgapR : Q.familyEnergy E-P.familyEnergy E ≤ ((ν : ℝ)/(2*((c : ℝ)+1)))^2 := by
    simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,
      Rat.cast_ofNat,Rat.cast_one] using hgap
  have hcolour (e : Face k (Fin m)) :=
    hfinal n hn V hsize P Q hP hQ hQP e (f e)
      (fun j => (hweak j e).le)
      (fun j => (hQP.profileEnergy_gap_le_family E j e).trans hgapR)
  choose g hregular hedit using hcolour
  refine ⟨P, Q, g, hP₀, hQ₀, hQP, hP, hQ, hweak, hgapR, ?_, hedit⟩
  intro e p j
  by_cases hp : (P.cell e p).Nonempty
  · exact hregular e p hp j
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp hp
    rw [hemp]
    intro B _ hB _
    have hBempty : B = ∅ := Finset.subset_empty.mp hB
    simp only [hBempty, relativeDensity_empty, sub_self, abs_zero]
    exact (Rat.cast_pos.mpr (hγ P.size)).le

end
end SingletonTransfer.Regularity.ComplexPartition
