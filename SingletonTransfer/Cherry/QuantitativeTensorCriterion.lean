module

public import SingletonTransfer.Cherry.TensorCriterion
public import SingletonTransfer.Density.DirectedWeightedSeeds

/-!
# Uniform positive tensor margins before every constituent alphabet

The seed fixes a positive count before the product-cut error, the step
alphabet, and the required index order. Every constituent is approximated
separately, and the exact linear-support bound recovers a positive original count.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open WeightedKernel Regularity

universe u v
attribute [local instance] Classical.propDecidable

theorem exists_uniform_tensor_count
    {ι : Type v} (r : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (r i+2)))
    (mmax hmax E : ℕ)
    (hm : ∀ i, Fintype.card (Face 2 (Fin (r i+2))) ≤ mmax)
    (hr : ∀ i, r i ≤ hmax) (hE : ∀ i, (F i).edges.card ≤ E)
    {d τ s : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (hs : 0 < s)
    (hseed : ∀ (C : Type) [Fintype C] (P : Palette 3 C) (μ : C → ℝ),
      Palette.IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ (d-2*τ) →
        ∃ i, s ≤ (F i).facePalette.homDensity P μ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, 3 ≤ n ∧ ∀ (X : Type u) [Fintype X] [Nonempty X],
      ∀ T : TensorModel (Fin n) X, T.CompletionDense d →
        ∃ i, ∃ f : Fin (r i+2) ↪o Fin n, c ≤ T.count (F i) f := by
  have hseed' : ∀ (C : Type) [Fintype C] (P : Palette 3 C) (μ : C → ℝ),
      Palette.IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ ((d-τ)-τ) →
        ∃ i, s ≤ (F i).facePalette.homDensity P μ := by
    intro C _ P μ hμ hP
    apply hseed C P μ hμ
    convert hP using 1
    ring
  obtain ⟨c,hc,hobs⟩ := exists_positive_evaluation_count.{u,v} r F mmax hmax E hm hr hE
    hτ hτone hs hseed'
  let ε := τ^E*c/(2*((E : ℝ)+1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨Q,hQ,happ⟩ := exists_finite_step_tensor.{0,u} hε
  obtain ⟨n,hn,hcount⟩ := hobs Q
  refine ⟨ε,hε,n,hn,?_⟩
  intro X _ _ T hT
  choose S hcut hdegree using fun e : Face 3 (Fin n) =>
    happ (Fin 3) (fun _ => X) (fun i => T.weight (KGraph.faceTuple e.val e.property i))
      (fun _ => T.probability _) (T.tensor e) (T.bounded e)
  have hthreshold : (T.thresholdModel S hQ τ).CompletionDense (d-τ) :=
    T.thresholdModel_dense S hQ hτ.le (fun e => hdegree e d (hT e))
  obtain ⟨i,f,hif⟩ := hcount X (T.thresholdModel S hQ τ) hthreshold
  let W := fun e : Face 3 (Fin n) => (S e).value
  have hW : ∀ e x, W e x ∈ Set.Icc (0 : ℝ) 1 := fun e _ => (S e).bounded _
  have hstep := T.thresholdModel_count_lower S hQ hτ.le (F i) f
  change τ^(F i).edges.card * (T.thresholdModel S hQ τ).count (F i) f ≤
    (T.withTensors W hW).count (F i) f at hstep
  have hlower : τ^E*c ≤ (T.withTensors W hW).count (F i) f := by
    have hp : τ^E ≤ τ^(F i).edges.card := pow_le_pow_of_le_one hτ.le hτone.le (hE i)
    exact ((mul_le_mul_of_nonneg_right hp hc.le).trans
      (mul_le_mul_of_nonneg_left hif (pow_nonneg hτ.le _))).trans hstep
  have herr := T.abs_count_sub_le W hW hcut (F i) f
  have herror : ((F i).edges.card : ℝ)*ε ≤ (E : ℝ)*ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hE i)) hε.le
  have heq : 2*((E : ℝ)+1)*ε = τ^E*c := by
    dsimp only [ε]
    field_simp
  refine ⟨i,f,?_⟩
  have hEε : 0 ≤ (E : ℝ)*ε := mul_nonneg (Nat.cast_nonneg E) hε.le
  nlinarith only [hlower,(abs_le.mp herr).1,herror,heq,hε,hEε]

open scoped BigOperators

theorem exists_uniform_tensor_count_above_directed
    {ι : Type v} [Fintype ι] (r : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (r i+2)))
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ}
    (hd : DirectedDensity.density (fun i => (F i).facePalette) < d) :
    ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, 3 ≤ n ∧ ∀ (X : Type u) [Fintype X] [Nonempty X],
      ∀ T : TensorModel (Fin n) X, T.CompletionDense d →
        ∃ i, ∃ f : Fin (r i+2) ↪o Fin n, c ≤ T.count (F i) f := by
  let a := DirectedDensity.density (fun i => (F i).facePalette)
  let τ := min ((d-a)/4) (1/2)
  have hτ : 0 < τ := lt_min (div_pos (sub_pos.mpr hd) (by norm_num)) (by norm_num)
  have hτone : τ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ha : a < d-2*τ := by
    have h := min_le_left ((d-a)/4) (1/2 : ℝ)
    change τ ≤ (d-a)/4 at h
    linarith only [hd,h]
  obtain ⟨s,hs,hseed⟩ := DirectedDensity.exists_weighted_positive_count
    (fun i => (F i).facePalette) (fun i => KGraph.facePalette_tuples_nonempty (hF i)) ha
  exact exists_uniform_tensor_count r F
    (∑ i, Fintype.card (Face 2 (Fin (r i+2)))) (∑ i, r i) (∑ i, (F i).edges.card)
    (fun i => Finset.single_le_sum (f := fun j => Fintype.card (Face 2 (Fin (r j+2))))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    (fun i => Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    (fun i => Finset.single_le_sum (f := fun j => (F j).edges.card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    hτ hτone hs hseed

end SingletonTransfer.Cherry
