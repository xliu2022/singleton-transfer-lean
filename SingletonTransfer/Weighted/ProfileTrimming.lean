module

public import SingletonTransfer.Weighted.LawMixture
public import SingletonTransfer.Weighted.RestrictionMean

/-!
# Removing profiles with small marginal letters

The reference law may have arbitrary correlations between its coordinates.
Only its actual one-coordinate pushforwards enter the retained set.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

variable {J : Type u} {A : Type v} [Fintype J] [Fintype A]

def profileMarginal (p : (J → A) → ℝ) (j : J) : A → ℝ :=
  Palette.pushWeight (fun θ => θ j) p

def retainedProfiles (p : (J → A) → ℝ) (ζ : ℝ) : Finset (J → A) :=
  Finset.univ.filter fun θ => ∀ j, ζ ≤ profileMarginal p j (θ j)

@[simp] theorem mem_retainedProfiles (p : (J → A) → ℝ) (ζ : ℝ) (θ : J → A) :
    θ ∈ retainedProfiles p ζ ↔ ∀ j, ζ ≤ profileMarginal p j (θ j) := by
  simp only [retainedProfiles, Finset.mem_filter, Finset.mem_univ, true_and]

theorem isProbabilityWeight_profileMarginal {p : (J → A) → ℝ}
    (hp : Palette.IsProbabilityWeight p) (j : J) :
    Palette.IsProbabilityWeight (profileMarginal p j) := hp.pushWeight _

theorem small_atom_mass_le (p : A → ℝ)
    {ζ : ℝ} (hζ : 0 ≤ ζ) :
    mean p (fun a => if p a < ζ then (1 : ℝ) else 0) ≤ (Fintype.card A : ℝ) * ζ := by
  calc
    _ ≤ ∑ _a : A, ζ := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : p a < ζ
      · simpa only [ha, ite_true, mul_one] using ha.le
      · simpa only [ha, ite_false, mul_zero] using hζ
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem mass_retainedProfiles_compl_le {p : (J → A) → ℝ}
    (hp : Palette.IsProbabilityWeight p) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    mass p (retainedProfiles p ζ)ᶜ ≤
      (Fintype.card J : ℝ) * (Fintype.card A : ℝ) * ζ := by
  classical
  have hpoint (θ : J → A) :
      indicator (retainedProfiles p ζ)ᶜ θ ≤
        ∑ j, if profileMarginal p j (θ j) < ζ then (1 : ℝ) else 0 := by
    by_cases hθ : θ ∈ retainedProfiles p ζ
    · simp only [indicator, Finset.mem_compl, hθ, not_true_eq_false, ite_false]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
    · have hex : ∃ j, profileMarginal p j (θ j) < ζ := by
        simpa only [mem_retainedProfiles, not_forall, not_le] using hθ
      obtain ⟨j, hj⟩ := hex
      simp only [indicator, Finset.mem_compl, hθ, not_false_eq_true, ite_true]
      have h := Finset.single_le_sum
        (f := fun i => if profileMarginal p i (θ i) < ζ then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
      simpa only [hj, ite_true] using h
  rw [← mean_indicator]
  calc
    _ ≤ mean p (fun θ => ∑ j, if profileMarginal p j (θ j) < ζ then (1 : ℝ) else 0) :=
      mean_mono hp.1 hpoint
    _ = ∑ j, mean (profileMarginal p j)
        (fun a => if profileMarginal p j a < ζ then (1 : ℝ) else 0) := by
      rw [mean_sum]
      apply Finset.sum_congr rfl
      intro j _
      change _ = mean (Palette.pushWeight (fun θ : J → A => θ j) p)
        (fun a => if profileMarginal p j a < ζ then (1 : ℝ) else 0)
      rw [mean_pushWeight]
      apply congrArg (mean p)
      funext θ
      dsimp only [Function.comp_apply]
    _ ≤ ∑ _j : J, (Fintype.card A : ℝ) * ζ :=
      Finset.sum_le_sum fun j _ => small_atom_mass_le (profileMarginal p j) hζ
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem one_sub_le_mass_retainedProfiles {p : (J → A) → ℝ}
    (hp : Palette.IsProbabilityWeight p) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    1 - (Fintype.card J : ℝ) * (Fintype.card A : ℝ) * ζ ≤
      mass p (retainedProfiles p ζ) := by
  have h := mass_retainedProfiles_compl_le hp hζ
  rw [mass_compl_eq_one_sub hp] at h
  linarith only [h]

end SingletonTransfer.WeightedKernel
