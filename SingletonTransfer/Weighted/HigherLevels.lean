module

public import SingletonTransfer.Weighted.Sections

/-!
# Contraction above the first level

Functions with zero mean and zero coordinate averages gain two factors of
the coordinate contraction. The proof splits off one coordinate and uses
orthogonal finite-sum decompositions, without assuming a product spectrum.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v

section Binary
variable {A : Type u} {B : Type v} [Fintype A] [Fintype B]

theorem apply_sum {J : Type*} [Fintype J] (μ : A → ℝ) (K : A → A → ℝ)
    (f : J → A → ℝ) (x : A) :
    apply μ K (fun y => ∑ j, f j y) x = ∑ j, apply μ K (f j) x := by
  simp only [apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_apply_prod_left {μ : A → ℝ} (ν : B → ℝ)
    {K : A → A → ℝ} (L : B → B → ℝ) (hK : DoublyStochastic μ K)
    (f : A × B → ℝ) (b : B) :
    mean μ (fun a => apply (prodWeight μ ν) (prodKernel K L) f (a, b)) =
      apply ν L (fun y => mean μ (fun a => f (a, y))) b := by
  simp_rw [apply_prod]
  rw [hK.mean_apply]
  exact mean_apply_left ν μ L (fun p => f (p.2, p.1)) b

theorem mean_apply_prod_right (μ : A → ℝ) {ν : B → ℝ}
    (K : A → A → ℝ) {L : B → B → ℝ} (hL : DoublyStochastic ν L)
    (f : A × B → ℝ) (a : A) :
    mean ν (fun b => apply (prodWeight μ ν) (prodKernel K L) f (a, b)) =
      apply μ K (fun x => mean ν (fun b => f (x, b))) a := by
  simp_rw [apply_prod]
  rw [mean_apply_left μ ν K (fun p => apply ν L (fun y => f (p.1, y)) p.2) a]
  simp_rw [hL.mean_apply]

theorem apply_prod_right_lift {μ : A → ℝ} (ν : B → ℝ)
    {K : A → A → ℝ} (L : B → B → ℝ) (hK : DoublyStochastic μ K)
    (f : B → ℝ) (p : A × B) :
    apply (prodWeight μ ν) (prodKernel K L) (fun q => f q.2) p = apply ν L f p.2 := by
  rw [apply_prod]
  exact hK.apply_const (apply ν L f p.2) p.1

theorem apply_prod_left_lift (μ : A → ℝ) {ν : B → ℝ}
    (K : A → A → ℝ) {L : B → B → ℝ} (hL : DoublyStochastic ν L)
    (f : A → ℝ) (p : A × B) :
    apply (prodWeight μ ν) (prodKernel K L) (fun q => f q.1) p = apply μ K f p.1 := by
  rw [apply_prod]
  simp_rw [hL.apply_const]

theorem normSq_prod_decomposition_right {μ : A → ℝ} (ν : B → ℝ)
    (hμ : Palette.IsProbabilityWeight μ) (h : B → ℝ) (g : A × B → ℝ)
    (hg : ∀ b, mean μ (fun a => g (a, b)) = 0) :
    normSq (prodWeight μ ν) (fun p => h p.2 + g p) =
      normSq ν h + normSq (prodWeight μ ν) g := by
  have hc (b : B) : normSq μ (fun a => h b + g (a, b)) =
      (h b) ^ 2 + normSq μ (fun a => g (a, b)) := by
    rw [normSq_add, normSq_const hμ, inner_const_left, hg]
    ring
  rw [normSq_prod_swap, normSq_prod_swap]
  simp_rw [hc]
  simp only [mul_add, Finset.sum_add_distrib]
  rfl

/-- Centering in both factors gives two independent contractions. -/
theorem doublyCentered_prod_bound {μ : A → ℝ} {ν : B → ℝ}
    {K : A → A → ℝ} {L : B → B → ℝ} {ρ : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (hρK : MeanZeroBound μ K ρ) (hρL : MeanZeroBound ν L ρ)
    (f : A × B → ℝ)
    (hrow : ∀ a, mean ν (fun b => f (a, b)) = 0)
    (hcol : ∀ b, mean μ (fun a => f (a, b)) = 0) :
    normSq (prodWeight μ ν) (apply (prodWeight μ ν) (prodKernel K L) f) ≤
      ρ ^ 4 * normSq (prodWeight μ ν) f := by
  let H : A × B → ℝ := fun p => apply ν L (fun b => f (p.1, b)) p.2
  have hH (b : B) : mean μ (fun a => H (a, b)) = 0 := by
    change mean μ (fun a => apply ν L (fun z => f (a, z)) b) = 0
    rw [mean_apply_left ν μ L (fun p => f (p.2, p.1))]
    simp only [hcol, apply, mul_zero, Finset.sum_const_zero]
  have hfirst : normSq (prodWeight μ ν)
      (apply (prodWeight μ ν) (prodKernel K L) f) ≤ ρ ^ 2 * normSq (prodWeight μ ν) H := by
    rw [normSq_prod_swap, normSq_prod_swap, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    have hb := mul_le_mul_of_nonneg_left (hρK (fun a => H (a, b)) (hH b)) (hν.1 b)
    simpa only [apply_prod, H, mul_left_comm] using hb
  have hsecond : normSq (prodWeight μ ν) H ≤ ρ ^ 2 * normSq (prodWeight μ ν) f := by
    rw [normSq_prod, normSq_prod, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have ha := mul_le_mul_of_nonneg_left (hρL (fun b => f (a, b)) (hrow a)) (hμ.1 a)
    simpa only [H, mul_left_comm] using ha
  calc
    normSq (prodWeight μ ν) (apply (prodWeight μ ν) (prodKernel K L) f) ≤
        ρ ^ 2 * normSq (prodWeight μ ν) H := hfirst
    _ ≤ ρ ^ 2 * (ρ ^ 2 * normSq (prodWeight μ ν) f) :=
      mul_le_mul_of_nonneg_left hsecond (sq_nonneg ρ)
    _ = ρ ^ 4 * normSq (prodWeight μ ν) f := by ring

theorem prod_bound_of_headMean {μ : A → ℝ} {ν : B → ℝ}
    {K : A → A → ℝ} {L : B → B → ℝ} {ρ : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (hK : DoublyStochastic μ K)
    (hρK : MeanZeroBound μ K ρ) (hρL : MeanZeroBound ν L ρ)
    (f : A × B → ℝ) (hrow : ∀ a, mean ν (fun b => f (a, b)) = 0)
    (hhead : normSq ν (apply ν L (fun b => mean μ (fun a => f (a, b)))) ≤
      ρ ^ 4 * normSq ν (fun b => mean μ (fun a => f (a, b)))) :
    normSq (prodWeight μ ν) (apply (prodWeight μ ν) (prodKernel K L) f) ≤
      ρ ^ 4 * normSq (prodWeight μ ν) f := by
  let h : B → ℝ := fun b => mean μ (fun a => f (a, b))
  let g : A × B → ℝ := fun p => f p - h p.2
  have hh : mean ν h = 0 := by
    change mean ν (fun b => mean μ (fun a => f (a, b))) = 0
    rw [mean_swap ν μ (fun b a => f (a, b))]
    change mean μ (fun a => mean ν (fun b => f (a, b))) = 0
    simp_rw [hrow]
    simp only [mean, mul_zero, Finset.sum_const_zero]
  have hgrow (a : A) : mean ν (fun b => g (a, b)) = 0 := by
    change mean ν (fun b => f (a, b) - h b) = 0
    rw [mean_sub, hrow, hh]
    ring
  have hgcol (b : B) : mean μ (fun a => g (a, b)) = 0 := by
    change mean μ (fun a => f (a, b) - h b) = 0
    rw [mean_sub_const_eq hμ]
    exact sub_self _
  have hsplit : f = fun p => h p.2 + g p := by
    funext p
    dsimp [g]
    ring
  have hnorm : normSq (prodWeight μ ν) f = normSq ν h + normSq (prodWeight μ ν) g := by
    conv_lhs => rw [hsplit]
    exact normSq_prod_decomposition_right ν hμ h g hgcol
  have hop : apply (prodWeight μ ν) (prodKernel K L) f =
      fun p => apply ν L h p.2 + apply (prodWeight μ ν) (prodKernel K L) g p := by
    funext p
    rw [hsplit, apply_add, apply_prod_right_lift ν L hK]
  have hB (b : B) :
      mean μ (fun a => apply (prodWeight μ ν) (prodKernel K L) g (a, b)) = 0 := by
    rw [mean_apply_prod_left ν L hK]
    simp only [hgcol, apply, mul_zero, Finset.sum_const_zero]
  have hgbound := doublyCentered_prod_bound hμ hν hρK hρL g hgrow hgcol
  calc
    normSq (prodWeight μ ν) (apply (prodWeight μ ν) (prodKernel K L) f) =
        normSq ν (apply ν L h) +
          normSq (prodWeight μ ν) (apply (prodWeight μ ν) (prodKernel K L) g) := by
      rw [hop]
      exact normSq_prod_decomposition_right ν hμ _ _ hB
    _ ≤ ρ ^ 4 * normSq ν h + ρ ^ 4 * normSq (prodWeight μ ν) g :=
      add_le_add hhead hgbound
    _ = ρ ^ 4 * normSq (prodWeight μ ν) f := by rw [hnorm]; ring

end Binary

variable {ι : Type u} {X : ι → Type v}
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]

omit [Fintype ι] [∀ i, Fintype (X i)] in
theorem update_piSplitAt_symm_other (i : ι) (a : X i)
    (z : ∀ j : { j // j ≠ i }, X j) (j : { j // j ≠ i }) (b : X j) :
    (Equiv.piSplitAt i X).symm (a, Function.update z j b) =
      Function.update ((Equiv.piSplitAt i X).symm (a, z)) j.val b := by
  apply (Equiv.piSplitAt i X).injective
  apply Prod.ext
  · simp [Equiv.piSplitAt, Ne.symm j.property]
  · funext k
    by_cases hkj : k = j
    · subst k
      simp [Equiv.piSplitAt, j.property]
    · have hval : k.val ≠ j.val := fun h => hkj (Subtype.ext h)
      simp [Equiv.piSplitAt, k.property, hkj, hval]

theorem coordinateMean_split_mean (μ : ∀ i, X i → ℝ)
    (f : (∀ i, X i) → ℝ) (i : ι) (j : { j // j ≠ i }) (a : X j) :
    coordinateMean (fun k : { k // k ≠ i } => μ k)
        (fun z => mean (μ i) (fun b => f ((Equiv.piSplitAt i X).symm (b, z)))) j a =
      coordinateMean μ f j.val a := by
  unfold coordinateMean
  rw [mean_pi_split μ _ i, mean_swap]
  simp_rw [update_piSplitAt_symm_other]

/-- The actual product operator contracts the orthogonal complement of the
constant and first levels by at most `ρ²`, in squared-norm form. -/
theorem higherLevel_bound {μ : ∀ i, X i → ℝ} {K : ∀ i, X i → X i → ℝ} {ρ : ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hρ : ∀ i, MeanZeroBound (μ i) (K i) ρ)
    (f : (∀ i, X i) → ℝ) (hf : mean (piWeight μ) f = 0)
    (hsections : ∀ i a, coordinateMean μ f i a = 0) :
    normSq (piWeight μ) (apply (piWeight μ) (piKernel K) f) ≤
      ρ ^ 4 * normSq (piWeight μ) f := by
  classical
  generalize hn : Fintype.card ι = n
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
      let : IsEmpty ι := hempty
      have hone (x y : ∀ i, X i) : piKernel K x y = 1 := by simp [piKernel]
      have hop : apply (piWeight μ) (piKernel K) f = fun _ => 0 := by
        funext x
        simpa only [apply, hone, mul_one, mean] using hf
      rw [hop]
      have hnonneg := mul_nonneg (pow_nonneg (sq_nonneg ρ) 2)
        (normSq_nonneg (isProbabilityWeight_pi hμ).1 f)
      simpa only [normSq, zero_pow (by decide : 2 ≠ 0), mul_zero,
        Finset.sum_const_zero, ← pow_mul] using hnonneg
    | inr hnonempty =>
      obtain ⟨i⟩ := hnonempty
      let F : X i × (∀ j : { j // j ≠ i }, X j) → ℝ :=
        fun p => f ((Equiv.piSplitAt i X).symm p)
      let h : (∀ j : { j // j ≠ i }, X j) → ℝ := fun z => mean (μ i) (fun a => F (a, z))
      have hcard : Fintype.card { j : ι // j ≠ i } < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
      have hh : mean (piWeight (fun j : { j // j ≠ i } => μ j)) h = 0 := by
        dsimp [h, F]
        rw [mean_swap, ← mean_pi_split μ f i]
        exact hf
      have hhsections (j : { j // j ≠ i }) (a : X j) :
          coordinateMean (fun j : { j // j ≠ i } => μ j) h j a = 0 := by
        exact (coordinateMean_split_mean μ f i j a).trans (hsections j a)
      have hhead := ih (Fintype.card { j : ι // j ≠ i }) hcard
        (ι := { j : ι // j ≠ i }) (X := fun j => X j)
        (μ := fun j => μ j) (K := fun j => K j)
        (fun j => hμ j) (fun j => hK j) (fun j => hKpos j) (fun j => hρ j)
        h hh hhsections rfl
      have hrow (a : X i) : mean (piWeight (fun j : { j // j ≠ i } => μ j))
          (fun z => F (a, z)) = 0 :=
        (coordinateMean_eq_split hμ f i a).symm.trans (hsections i a)
      have hbound := prod_bound_of_headMean (hμ i)
        (isProbabilityWeight_pi (fun j : { j // j ≠ i } => hμ j)) (hK i) (hρ i)
        (meanZeroBound_pi (fun j : { j // j ≠ i } => hμ j)
          (fun j => hK j) (fun j => hKpos j) (fun j => hρ j)) F hrow hhead
      rw [normSq_pi_split μ _ i, normSq_pi_split μ f i]
      simpa only [apply_pi_split μ K f i, Equiv.apply_symm_apply, F] using hbound

theorem higherPart_bound {μ : ∀ i, X i → ℝ} {K : ∀ i, X i → X i → ℝ} {ρ : ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hρ : ∀ i, MeanZeroBound (μ i) (K i) ρ) (f : (∀ i, X i) → ℝ) :
    normSq (piWeight μ) (apply (piWeight μ) (piKernel K) (higherPart μ f)) ≤
      ρ ^ 4 * normSq (piWeight μ) (higherPart μ f) :=
  higherLevel_bound hμ hK hKpos hρ _ (mean_higherPart hμ f) (coordinateMean_higherPart hμ f)

/-- Applying the product kernel to a function of one coordinate applies
only that coordinate's kernel. -/
theorem apply_pi_coordinate_lift {μ : ∀ i, X i → ℝ} {K : ∀ i, X i → X i → ℝ}
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (i : ι) (g : X i → ℝ) (x : ∀ i, X i) :
    apply (piWeight μ) (piKernel K) (fun y => g (y i)) x = apply (μ i) (K i) g (x i) := by
  rw [apply_pi_split μ K _ i x]
  have he (p : X i × (∀ j : { j // j ≠ i }, X j)) :
      g (((Equiv.piSplitAt i X).symm p) i) = g p.1 := by simp [Equiv.piSplitAt]
  simp_rw [he]
  exact apply_prod_left_lift (μ i) (K i)
    (DoublyStochastic.pi (fun j : { j // j ≠ i } => hK j)) g (Equiv.piSplitAt i X x)

/-- Coordinate averaging commutes with the product operator, including at
colors whose probability weight is zero. -/
theorem coordinateMean_apply_pi {μ : ∀ i, X i → ℝ} {K : ∀ i, X i → X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (f : (∀ i, X i) → ℝ) (i : ι) (a : X i) :
    coordinateMean μ (apply (piWeight μ) (piKernel K) f) i a =
      apply (μ i) (K i) (coordinateMean μ f i) a := by
  calc
    coordinateMean μ (apply (piWeight μ) (piKernel K) f) i a =
        mean (piWeight (fun j : { j // j ≠ i } => μ j)) (fun z =>
          apply (prodWeight (μ i) (piWeight (fun j : { j // j ≠ i } => μ j)))
            (prodKernel (K i) (piKernel (fun j : { j // j ≠ i } => K j)))
            (fun p => f ((Equiv.piSplitAt i X).symm p)) (a, z)) := by
      rw [coordinateMean_eq_split hμ]
      apply congrArg (mean (piWeight (fun j : { j // j ≠ i } => μ j)))
      funext z
      simpa only [Equiv.apply_symm_apply] using
        (apply_pi_split μ K f i ((Equiv.piSplitAt i X).symm (a, z)))
    _ = apply (μ i) (K i) (fun b =>
        mean (piWeight (fun j : { j // j ≠ i } => μ j))
          (fun z => f ((Equiv.piSplitAt i X).symm (b, z)))) a :=
      mean_apply_prod_right (μ i) (K i)
        (DoublyStochastic.pi (fun j : { j // j ≠ i } => hK j))
        (fun p => f ((Equiv.piSplitAt i X).symm p)) a
    _ = apply (μ i) (K i) (coordinateMean μ f i) a := by
      apply congrArg (fun g => apply (μ i) (K i) g a)
      funext b
      exact (coordinateMean_eq_split hμ f i b).symm

end SingletonTransfer.WeightedKernel
