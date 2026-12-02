module

public import SingletonTransfer.Cherry.K5BlockSamplingTail
public import SingletonTransfer.Weighted.FiniteAvoidance
public import SingletonTransfer.Weighted.FinFirstEnergy
public import SingletonTransfer.Reduced.CoordinateSamplingBudget

/-!
# Cleaning rare cherries by an actual independent sample

Each pair class has its own finite probability law.  For a fixed sampled
cherry, integrating its two entries leaves an independent completion
sample.  A finite Hoeffding bound and union bound therefore control all
sampled cherries simultaneously, independently of the original alphabet.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.K5Sampling

open WeightedKernel Reduced.Sampling K5Averaging
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

def truthValue (P : Prop) : ℝ := if P then 1 else 0

theorem truthValue_mem_Icc (P : Prop) : truthValue P ∈ Set.Icc (0 : ℝ) 1 := by
  unfold truthValue
  split_ifs <;> norm_num

theorem event_eq_mean_truthValue {Y : Type*} [Fintype Y] (ν : Y → ℝ) (P : Y → Prop) :
    event ν P = mean ν (fun x => truthValue (P x)) := rfl

theorem exists_length_sq_mul_exp_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ (ℓ : ℝ)^2 * Real.exp (-a * ℓ) ≤ b := by
  let c := min 1 b
  have hc : 0 < c := lt_min (by norm_num) hb
  obtain ⟨ℓ, hℓ, htail⟩ := exists_length_mul_exp_le (half_pos ha) hc
  refine ⟨ℓ, hℓ, ?_⟩
  have he : Real.exp (-a * (ℓ : ℝ)) = (Real.exp (-(a / 2) * ℓ))^2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he, ← mul_pow]
  have ht0 : 0 ≤ (ℓ : ℝ) * Real.exp (-(a / 2) * ℓ) := by positivity
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcb : c ≤ b := min_le_right _ _
  nlinarith

def completionSampleBudget (j t ℓ : ℕ) (δ τ : ℝ) : Prop :=
  (t : ℝ) * (ℓ : ℝ)^2 * (τ + Real.exp (-2 * δ^2 * ℓ)) +
    (2 * (j : ℝ)) * Real.exp (-2 * δ^2 * ℓ) < 1

theorem exists_completion_sample_parameters (j t : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∃ τ : ℝ, 0 < τ ∧ completionSampleBudget j t ℓ δ τ := by
  obtain ⟨ℓ, hℓ, htail⟩ := exists_length_sq_mul_exp_le
    (by positivity : (0 : ℝ) < 2 * δ^2)
    (by positivity : (0 : ℝ) < 1 / (4 * ((t : ℝ) + 2 * j + 1)))
  let τ : ℝ := 1 / (4 * ((t : ℝ) + 1) * (ℓ : ℝ)^2)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  refine ⟨ℓ, hℓ, τ, hτ, ?_⟩
  let E := Real.exp (-2 * δ^2 * (ℓ : ℝ))
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓsq : (1 : ℝ) ≤ (ℓ : ℝ)^2 := by nlinarith
  have hsingle : E ≤ (ℓ : ℝ)^2 * E := le_mul_of_one_le_left hE hℓsq
  have htail' : (ℓ : ℝ)^2 * E ≤ 1 / (4 * ((t : ℝ) + 2 * j + 1)) := by
    simpa only [E, neg_mul] using htail
  have htails : ((t : ℝ) + 2 * j) * (ℓ : ℝ)^2 * E ≤ 1 / 4 := by
    calc
      _ ≤ ((t : ℝ) + 2 * j + 1) * ((ℓ : ℝ)^2 * E) := by nlinarith
      _ ≤ ((t : ℝ) + 2 * j + 1) * (1 / (4 * ((t : ℝ) + 2 * j + 1))) :=
        mul_le_mul_of_nonneg_left htail' (by positivity)
      _ = _ := by field_simp
  have hrare : (t : ℝ) * (ℓ : ℝ)^2 * τ ≤ 1 / 4 := by
    have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
    have he : (t : ℝ) * (ℓ : ℝ)^2 * τ = (t : ℝ) / (4 * ((t : ℝ) + 1)) := by
      dsimp [τ]
      field_simp
    rw [he]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((t : ℝ) + 1))).mpr
    linarith
  have hweighted := mul_le_mul_of_nonneg_left hsingle
    (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ))
  unfold completionSampleBudget
  change (t : ℝ) * (ℓ : ℝ)^2 * (τ + E) + (2 * (j : ℝ)) * E < 1
  nlinarith

variable {J : Type u} {X : Type v} [Fintype J] [DecidableEq J] [Fintype X]

theorem weighted_sample_average_expectation {ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ) (f : X → ℝ) :
    mean (piWeight (fun _ : Fin ℓ => μ)) (fun x => average (f ∘ x)) = mean μ f := by
  simp only [average, Function.comp_apply, Fintype.card_fin, div_eq_mul_inv]
  rw [mean_mul_const, mean_sum]
  simp_rw [mean_coordinate_lift (fun _ => hμ)]
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem weighted_sample_lower_tail {ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (f : X → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    event (piWeight (fun _ : Fin ℓ => μ))
      (fun x => average (f ∘ x) ≤ mean μ f - δ) ≤ Real.exp (-2 * δ^2 * ℓ) := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hbudget : (ℓ : ℝ) * ∑ _ : Fin ℓ, (1 / (ℓ : ℝ))^2 ≤ 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    field_simp
  have ht := Probability.bounded_differences_lower_tail_weighted μ hμ
    (fun x : Fin ℓ → X => average (f ∘ x)) (fun _ => 1 / (ℓ : ℝ))
    (fun i x a => by simpa only [Fintype.card_fin] using sample_average_update_bound f hf i x a)
    δ ℓ hδ hbudget
  have he : (∑ x : Fin ℓ → X, average (f ∘ x) * ∏ i, μ (x i)) = mean μ f := by
    simpa only [mean, piWeight, mul_comm] using weighted_sample_average_expectation hℓ hμ f
  rw [he] at ht
  have hi (x : Fin ℓ → X) : average (f ∘ x) - mean μ f ≤ -δ ↔
      average (f ∘ x) ≤ mean μ f - δ := by
    constructor <;> intro h <;> linarith
  simp only [hi] at ht
  apply le_of_eq_of_le ?_ ht
  unfold event mean piWeight
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : average (f ∘ x) ≤ (∑ y, μ y * f y) - δ <;> simp [hx]

theorem mean_three_coordinates (ν : J → X → ℝ)
    (hν : ∀ j, Palette.IsProbabilityWeight (ν j)) (e : Fin 3 ↪ J)
    (F : X → X → X → ℝ) :
    mean (piWeight ν) (fun x => F (x (e 0)) (x (e 1)) (x (e 2))) =
      mean (ν (e 0)) (fun a => mean (ν (e 1)) (fun b => mean (ν (e 2)) (F a b))) := by
  have hm := mean_restrict_injective ν hν e e.injective
    (fun x : Fin 3 → X => F (x 0) (x 1) (x 2))
  change mean (piWeight ν) (fun x => F (x (e 0)) (x (e 1)) (x (e 2))) = _ at hm
  rw [hm, mean_pi_fin_succ_varying]
  apply congrArg (mean (ν (e 0)))
  funext a
  rw [mean_pi_fin_succ_varying]
  apply congrArg (mean (ν (e 1)))
  funext b
  rw [mean_pi_fin_succ_varying]
  apply congrArg (mean (ν (e 2)))
  funext c
  simp only [Fin.cons_zero]
  exact mean_const (isProbabilityWeight_pi (fun j : Fin 0 => hν (e j.succ.succ.succ))) _

variable {T : Type u} [Fintype T]

omit [Fintype T] in
/-- For one sampled cherry, rarity and the independent completion tail add.
The activation predicate can be arbitrary; `True` gives ordinary codegree
preservation and equality of colours gives monochromatic preservation. -/
theorem completion_row_failure_le {ℓ : ℕ} (hℓ : 0 < ℓ)
    (ν : J → X → ℝ) (hν : ∀ j, Palette.IsProbabilityWeight (ν j))
    (e : T → Fin 3 ↪ J) (R : T → X → X → X → Prop)
    (bad active : T → X → X → Prop) {d δ τ : ℝ} (hδ : 0 < δ)
    (hbad : ∀ t, mean (ν (e t 0)) (fun a => event (ν (e t 1)) (bad t a)) ≤ τ)
    (hdegree : ∀ t a b, ¬ bad t a b → active t a b →
      d ≤ event (ν (e t 2)) (R t a b)) (z : T × Fin ℓ × Fin ℓ) :
    event (piWeight (fun j => piWeight (fun _ : Fin ℓ => ν j))) (fun ω =>
      bad z.1 (ω (e z.1 0) z.2.1) (ω (e z.1 1) z.2.2) ∨
        (active z.1 (ω (e z.1 0) z.2.1) (ω (e z.1 1) z.2.2) ∧
          average (fun c => truthValue (R z.1 (ω (e z.1 0) z.2.1)
            (ω (e z.1 1) z.2.2) (ω (e z.1 2) c))) ≤ d - δ)) ≤
      τ + Real.exp (-2 * δ^2 * ℓ) := by
  let law : J → (Fin ℓ → X) → ℝ := fun j => piWeight (fun _ : Fin ℓ => ν j)
  have hlaw (j : J) : Palette.IsProbabilityWeight (law j) := isProbabilityWeight_pi (fun _ => hν j)
  let Ω := piWeight law
  let E := Real.exp (-2 * δ^2 * (ℓ : ℝ))
  let rowFail (z : T × Fin ℓ × Fin ℓ) (ω : J → Fin ℓ → X) : Prop :=
    bad z.1 (ω (e z.1 0) z.2.1) (ω (e z.1 1) z.2.2) ∨
      (active z.1 (ω (e z.1 0) z.2.1) (ω (e z.1 1) z.2.2) ∧
        average (fun c => truthValue (R z.1 (ω (e z.1 0) z.2.1)
          (ω (e z.1 1) z.2.2) (ω (e z.1 2) c))) ≤ d - δ)
  change event Ω (rowFail z) ≤ τ + E
  let F (x y v : Fin ℓ → X) : Prop :=
    bad z.1 (x z.2.1) (y z.2.2) ∨
      (active z.1 (x z.2.1) (y z.2.2) ∧
        average (fun c => truthValue (R z.1 (x z.2.1) (y z.2.2) (v c))) ≤ d - δ)
  have hpoint (x y : Fin ℓ → X) :
      event (law (e z.1 2)) (F x y) ≤
        (truthValue (bad z.1 (x z.2.1) (y z.2.2))) + E := by
    by_cases hb : bad z.1 (x z.2.1) (y z.2.2)
    · rw [truthValue, ite_eq_left hb]
      exact (event_le_one (hlaw _) _).trans (by have hE := Real.exp_nonneg (-2 * δ^2 * (ℓ : ℝ)); dsimp [E]; linarith)
    · rw [truthValue, ite_eq_right hb, zero_add]
      by_cases hc : active z.1 (x z.2.1) (y z.2.2)
      · apply le_trans ?_ (weighted_sample_lower_tail hℓ (hν (e z.1 2))
          (fun v => truthValue (R z.1 (x z.2.1) (y z.2.2) v))
          (fun v => truthValue_mem_Icc _) hδ.le)
        apply event_mono (hlaw _).1
        intro v hv
        have hlow := hdegree z.1 (x z.2.1) (y z.2.2) hb hc
        have hv' : average (fun c => truthValue (R z.1 (x z.2.1) (y z.2.2) (v c))) ≤ d - δ := by simpa only [F, hb, false_or, hc, true_and] using hv
        change _ ≤ mean (ν (e z.1 2)) (fun v => truthValue (R z.1 (x z.2.1) (y z.2.2) v)) - δ
        change d ≤ mean (ν (e z.1 2)) (fun v => truthValue (R z.1 (x z.2.1) (y z.2.2) v)) at hlow
        exact hv'.trans (sub_le_sub_right hlow δ)
      · simp only [F, hb, hc, false_and, or_self, event, ite_false]
        rw [mean_const (hlaw _)]
        exact Real.exp_nonneg _
  have he : event Ω (rowFail z) = mean (law (e z.1 0)) (fun x =>
      mean (law (e z.1 1)) (fun y => event (law (e z.1 2)) (F x y))) := by
    exact mean_three_coordinates law hlaw (e z.1) (fun x y v => truthValue (F x y v))
  rw [he]
  calc
    _ ≤ mean (law (e z.1 0)) (fun x => mean (law (e z.1 1)) (fun y =>
        (truthValue (bad z.1 (x z.2.1) (y z.2.2))) + E)) :=
      mean_mono (hlaw _).1 (fun x => mean_mono (hlaw _).1 (hpoint x))
    _ = mean (ν (e z.1 0)) (fun a => event (ν (e z.1 1)) (bad z.1 a)) + E := by
      simp_rw [mean_add, mean_const (hlaw _)]
      have hh (x : Fin ℓ → X) : mean (law (e z.1 1))
          (fun y => truthValue (bad z.1 (x z.2.1) (y z.2.2))) =
            event (ν (e z.1 1)) (bad z.1 (x z.2.1)) := by
        simpa only [event_eq_mean_truthValue, law] using mean_coordinate_lift (fun _ : Fin ℓ => hν (e z.1 1)) z.2.2
          (fun y => truthValue (bad z.1 (x z.2.1) y))
      simp_rw [hh]
      exact congrArg (fun x : ℝ => x + E)
        (mean_coordinate_lift (fun _ : Fin ℓ => hν (e z.1 0)) z.2.1
          (fun a => event (ν (e z.1 1)) (bad z.1 a)))
    _ ≤ _ := by linarith [hbad z.1]

/-- A single sample removes every prescribed rare cherry and preserves
all monochromatic completion degrees. Each class retains both colours. -/
theorem exists_clean_completion_sample {ℓ : ℕ} (hℓ : 0 < ℓ)
    (ν : J → X → ℝ) (hν : ∀ j, Palette.IsProbabilityWeight (ν j))
    (colour : J → X → Bool) (e : T → Fin 3 ↪ J)
    (R : T → X → X → X → Prop) (bad : T → X → X → Prop)
    {d δ τ : ℝ} (hδ : 0 < δ)
    (hcolour : ∀ j c, δ ≤ event (ν j) (fun x => colour j x = c))
    (hbad : ∀ t, mean (ν (e t 0)) (fun a => event (ν (e t 1)) (bad t a)) ≤ τ)
    (hdegree : ∀ t a b, ¬ bad t a b → colour (e t 0) a = colour (e t 1) b →
      d ≤ event (ν (e t 2)) (R t a b))
    (hbudget : completionSampleBudget (Fintype.card J) (Fintype.card T) ℓ δ τ) :
    ∃ ω : J → Fin ℓ → X,
      (∀ j c, 0 < average (fun a => truthValue (colour j (ω j a) = c))) ∧
      ∀ t a b, ¬ bad t (ω (e t 0) a) (ω (e t 1) b) ∧
        (colour (e t 0) (ω (e t 0) a) = colour (e t 1) (ω (e t 1) b) →
          d - δ < average (fun c =>
            truthValue (R t (ω (e t 0) a) (ω (e t 1) b) (ω (e t 2) c)))) := by
  let law : J → (Fin ℓ → X) → ℝ := fun j => piWeight (fun _ : Fin ℓ => ν j)
  have hlaw (j : J) : Palette.IsProbabilityWeight (law j) := isProbabilityWeight_pi (fun _ => hν j)
  let Ω := piWeight law
  have hΩ : Palette.IsProbabilityWeight Ω := isProbabilityWeight_pi hlaw
  let E := Real.exp (-2 * δ^2 * (ℓ : ℝ))
  let colourFail (q : J × Bool) (ω : J → Fin ℓ → X) : Prop :=
    average (fun a => truthValue (colour q.1 (ω q.1 a) = q.2)) ≤ 0
  let rowFail (z : T × Fin ℓ × Fin ℓ) (ω : J → Fin ℓ → X) : Prop :=
    bad z.1 (ω (e z.1 0) z.2.1) (ω (e z.1 1) z.2.2) ∨
      (colour (e z.1 0) (ω (e z.1 0) z.2.1) = colour (e z.1 1) (ω (e z.1 1) z.2.2) ∧
        average (fun c => truthValue (R z.1 (ω (e z.1 0) z.2.1) (ω (e z.1 1) z.2.2)
          (ω (e z.1 2) c))) ≤ d - δ)
  have hcolourFail (q : J × Bool) : event Ω (colourFail q) ≤ E := by
    change mean (piWeight law) (fun ω => truthValue (colourFail q ω)) ≤ E
    dsimp only [colourFail]
    rw [mean_coordinate_lift hlaw q.1 (fun x : Fin ℓ → X =>
      truthValue (average (fun a => truthValue (colour q.1 (x a) = q.2)) ≤ 0))]
    apply le_trans ?_ (weighted_sample_lower_tail hℓ (hν q.1)
      (fun x => truthValue (colour q.1 x = q.2))
      (fun x => truthValue_mem_Icc _) hδ.le)
    apply event_mono (hlaw q.1).1
    intro x hx
    change average (fun a => truthValue (colour q.1 (x a) = q.2)) ≤ _
    have hc := hcolour q.1 q.2
    change δ ≤ mean (ν q.1) (fun x => truthValue (colour q.1 x = q.2)) at hc
    linarith
  have hrowFail (z : T × Fin ℓ × Fin ℓ) : event Ω (rowFail z) ≤ τ + E := by
    exact completion_row_failure_le hℓ ν hν e R bad
      (fun t a b => colour (e t 0) a = colour (e t 1) b) hδ hbad hdegree z
  obtain ⟨ω, hrow, hcol⟩ := exists_avoid_two_families hΩ rowFail colourFail hrowFail hcolourFail (by
    simpa only [completionSampleBudget, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat, pow_two, E, mul_assoc, mul_comm, mul_left_comm] using hbudget)
  refine ⟨ω, fun j c => lt_of_not_ge (hcol (j, c)), ?_⟩
  intro t a b
  have h := hrow (t, a, b)
  change ¬ (bad t (ω (e t 0) a) (ω (e t 1) b) ∨ _) at h
  exact ⟨fun hb => h (Or.inl hb), fun hc => lt_of_not_ge (fun hh => h (Or.inr ⟨hc, hh⟩))⟩

theorem exists_relation_sample_parameters (t : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∃ τ : ℝ, 0 < τ ∧
      (t : ℝ) * (ℓ : ℝ)^2 * (τ + Real.exp (-2 * δ^2 * ℓ)) < 1 := by
  obtain ⟨ℓ, hℓ, τ, hτ, hbudget⟩ := exists_completion_sample_parameters 0 t hδ
  exact ⟨ℓ, hℓ, τ, hτ, by simpa only [completionSampleBudget, Nat.cast_zero,
    mul_zero, zero_mul, add_zero] using hbudget⟩

/-- The same finite sampling argument preserves every completion degree,
with no colour assumptions. The rare-pair tests are avoided simultaneously. -/
theorem exists_clean_relation_sample {ℓ : ℕ} (hℓ : 0 < ℓ)
    (ν : J → X → ℝ) (hν : ∀ j, Palette.IsProbabilityWeight (ν j))
    (e : T → Fin 3 ↪ J) (R : T → X → X → X → Prop)
    (bad : T → X → X → Prop) {d δ τ : ℝ} (hδ : 0 < δ)
    (hbad : ∀ t, mean (ν (e t 0)) (fun a => event (ν (e t 1)) (bad t a)) ≤ τ)
    (hdegree : ∀ t a b, ¬ bad t a b → d ≤ event (ν (e t 2)) (R t a b))
    (hbudget : (Fintype.card T : ℝ) * (ℓ : ℝ)^2 *
      (τ + Real.exp (-2 * δ^2 * ℓ)) < 1) :
    ∃ ω : J → Fin ℓ → X, ∀ t a b,
      ¬ bad t (ω (e t 0) a) (ω (e t 1) b) ∧
        d - δ < average (fun c => truthValue
          (R t (ω (e t 0) a) (ω (e t 1) b) (ω (e t 2) c))) := by
  let Ω := piWeight (fun j => piWeight (fun _ : Fin ℓ => ν j))
  have hΩ : Palette.IsProbabilityWeight Ω :=
    isProbabilityWeight_pi (fun j => isProbabilityWeight_pi (fun _ => hν j))
  let fail (z : T × Fin ℓ × Fin ℓ) (ω : J → Fin ℓ → X) : Prop :=
    bad z.1 (ω (e z.1 0) z.2.1) (ω (e z.1 1) z.2.2) ∨
      average (fun c => truthValue (R z.1 (ω (e z.1 0) z.2.1)
        (ω (e z.1 1) z.2.2) (ω (e z.1 2) c))) ≤ d - δ
  have hfail (z : T × Fin ℓ × Fin ℓ) : event Ω (fail z) ≤
      τ + Real.exp (-2 * δ^2 * ℓ) := by
    simpa only [true_and] using completion_row_failure_le hℓ ν hν e R bad
      (fun _ _ _ => True) hδ hbad (fun t a b hb _ => hdegree t a b hb) z
  obtain ⟨ω, hω⟩ := exists_forall_not_of_sum_mean_lt_one hΩ fail (by
    calc
      _ ≤ ∑ _ : T × Fin ℓ × Fin ℓ, (τ + Real.exp (-2 * δ^2 * ℓ)) :=
        Finset.sum_le_sum (fun z _ => hfail z)
      _ = (Fintype.card T : ℝ) * (ℓ : ℝ)^2 * (τ + Real.exp (-2 * δ^2 * ℓ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul, pow_two, mul_assoc]
      _ < 1 := hbudget)
  refine ⟨ω, ?_⟩
  intro t a b
  have h := hω (t, a, b)
  exact ⟨fun hb => h (Or.inl hb), lt_of_not_ge (fun hd => h (Or.inr hd))⟩

end SingletonTransfer.Cherry.K5Sampling
