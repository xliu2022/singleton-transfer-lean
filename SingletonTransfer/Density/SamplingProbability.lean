module

public import SingletonTransfer.Density.SamplingCounting
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite independent sampling

These probability estimates are used to pass from arbitrarily large hosts to
hosts of every sufficiently large order. Uniform samples are drawn with
replacement; the final union bound also excludes repeated vertices.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.SamplingProbability

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

universe u v



section FixedSet
variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
  [MeasurableSpace V] [MeasurableSingletonClass V]

/-- A zero-one membership indicator. -/
def hit (s : Finset V) (x : V) : ℝ := if x ∈ s then 1 else 0

omit [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V] in
lemma hit_mem_Icc (s : Finset V) (x : V) : hit s x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hit
  split_ifs <;> norm_num

omit [DecidableEq V] [Nonempty V] in
lemma uniformOn_real_finset (s : Finset V) :
    (uniformOn (Set.univ : Set V)).real (s : Set V) =
      (s.card : ℝ) / Fintype.card V := by
  rw [measureReal_def,uniformOn_univ,Measure.count_apply_finset]
  simp

omit [DecidableEq V] [Nonempty V] in
lemma uniformOn_real_event (P : V → Prop) [DecidablePred P] :
    (uniformOn (Set.univ : Set V)).real {x | P x} = finiteProb P := by
  have he : {x | P x} = (↑(Finset.univ.filter P) : Set V) := by ext x; simp
  rw [he,uniformOn_real_finset]
  rfl

omit [Nonempty V] in
lemma integral_hit (s : Finset V) :
    ∫ x, hit s x ∂uniformOn (Set.univ : Set V) =
      (s.card : ℝ) / Fintype.card V := by
  rw [← uniformOn_real_finset s]
  have h := integral_indicator_one (μ := uniformOn (Set.univ : Set V)) s.measurableSet
  simpa only [hit,Set.indicator,Finset.mem_coe,Pi.one_apply] using h

lemma centered_hit_subgaussian (s : Finset V) :
    HasSubgaussianMGF
      (fun x => (s.card : ℝ) / Fintype.card V - hit s x)
      (1 / 4) (uniformOn (Set.univ : Set V)) := by
  have hmeas : AEMeasurable (hit s) (uniformOn (Set.univ : Set V)) :=
    (measurable_of_finite (hit s)).aemeasurable
  have h := hasSubgaussianMGF_of_mem_Icc hmeas
    (ae_of_all _ (hit_mem_Icc s))
  convert h.neg using 1
  · funext x
    simp [integral_hit]
  · norm_num

/-- Hoeffding's inequality for the number of hits in independent uniform draws. -/
theorem iid_hits_lower_tail {ι : Type v} [Fintype ι]
    (s : Finset V) {r : ℝ} (hr : 0 ≤ r) :
    (uniformOn (Set.univ : Set (ι → V))).real
      {f | r ≤ (Fintype.card ι : ℝ) * ((s.card : ℝ) / Fintype.card V) -
        ∑ i, hit s (f i)} ≤
      Real.exp (- 2 * r ^ 2 / Fintype.card ι) := by
  let μ : Measure V := uniformOn Set.univ
  let Y : V → ℝ := fun x => (s.card : ℝ) / Fintype.card V - hit s x
  have hY : AEMeasurable Y μ := (measurable_of_finite Y).aemeasurable
  have hind : iIndepFun (fun (i : ι) (f : ι → V) => Y (f i))
      (Measure.pi (fun _ : ι => μ)) := by
    exact iIndepFun_pi (fun _ => hY)
  have hsub : ∀ i : ι, HasSubgaussianMGF (fun f : ι → V => Y (f i)) (1/4)
      (Measure.pi (fun _ : ι => μ)) := by
    intro i
    have hh : HasSubgaussianMGF Y (1/4)
        ((Measure.pi (fun _ : ι => μ)).map (fun f : ι → V => f i)) := by
      rw [(measurePreserving_eval (fun _ : ι => μ) i).map_eq]
      exact centered_hit_subgaussian s
    exact HasSubgaussianMGF.of_map (μ := Measure.pi (fun _ : ι => μ))
      (X := Y) (Y := fun f : ι → V => f i) (measurable_pi_apply i).aemeasurable hh
  have hh := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
    (s := Finset.univ) (c := fun _ : ι => (1/4 : ℝ≥0)) (fun i _ => hsub i) hr
  have hμ : uniformOn (Set.univ : Set (ι → V)) = Measure.pi (fun _ : ι => μ) := by
    simpa [μ] using (uniformOn_pi (f := fun _ : ι => (Set.univ : Set V)))
  rw [hμ]
  have hevent : {f : ι → V | r ≤ (Fintype.card ι : ℝ) *
        ((s.card : ℝ) / Fintype.card V) - ∑ i, hit s (f i)} =
      {f : ι → V | r ≤ ∑ i, Y (f i)} := by
    ext f
    simp [Y,Finset.sum_sub_distrib,Finset.sum_const]
  rw [hevent]
  have hden : 2 * (↑(∑ _i : ι, (1/4 : ℝ≥0)) : ℝ) = (Fintype.card ι : ℝ) / 2 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,NNReal.coe_mul,
      NNReal.coe_natCast,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    ring
  rw [hden] at hh
  convert hh using 1
  congr 1
  rw [div_div_eq_mul_div]
  ring

end FixedSet
section FiniteTail
variable {V : Type u} {ι : Type v} [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype ι] [DecidableEq ι]

omit [Fintype V] [Nonempty V] [DecidableEq ι] in
theorem sum_hit_eq_card (s : Finset V) (f : ι → V) :
    ∑ i, hit s (f i) = ((Finset.univ.filter (fun i => f i ∈ s)).card : ℝ) := by
  simp [hit]

/-- A purely finite form of the independent sampling tail estimate. -/
theorem finiteProb_hits_lower_tail (s : Finset V) {r : ℝ} (hr : 0 ≤ r) :
    finiteProb (fun f : ι → V =>
      r ≤ (Fintype.card ι : ℝ) * ((s.card : ℝ) / Fintype.card V) -
        ((Finset.univ.filter (fun i => f i ∈ s)).card : ℝ)) ≤
      Real.exp (- 2 * r ^ 2 / Fintype.card ι) := by
  let : MeasurableSpace V := ⊤
  have h := iid_hits_lower_tail (ι := ι) s hr
  rw [uniformOn_real_event] at h
  simpa only [sum_hit_eq_card] using h

end FiniteTail

end SingletonTransfer.SamplingProbability
