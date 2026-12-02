module

public import SingletonTransfer.Cherry.K5CleaningSample
public import SingletonTransfer.Cherry.K5SampledConstituents
public import SingletonTransfer.Palette.UniformCompletionSections
public import SingletonTransfer.Reduced.CompletionDegree
public import SingletonTransfer.Reduced.Projection
public import SingletonTransfer.Reduced.SamplingProducts

/-!
# From almost all completion lines to an actual dense sample

The sample size and exceptional-pair tolerance are chosen before the
constituent alphabet.  Independent labelled samples in the actual pair
classes retain every completion line.  Projection preserves every
forbidden reduced embedding.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.K5Sampling

open WeightedKernel Reduced.Sampling K5Averaging
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

def completionOrder (i : Fin 3) : Fin 3 ↪ Fin 3 :=
  ⟨![i.succAbove 0, i.succAbove 1, i], by fin_cases i <;> decide⟩

@[simp] theorem completionOrder_zero (i : Fin 3) :
    completionOrder i 0 = i.succAbove 0 := rfl

@[simp] theorem completionOrder_one (i : Fin 3) :
    completionOrder i 1 = i.succAbove 1 := rfl

@[simp] theorem completionOrder_two (i : Fin 3) :
    completionOrder i 2 = i := rfl

theorem uniformWeight_fin (M : ℕ) :
    Reduced.Sampling.uniformWeight (Fin M) = uniformFinWeight M := by
  funext x
  simp only [Reduced.Sampling.uniformWeight, uniformFinWeight, Fintype.card_fin]

theorem uniform_pair_event_eq_card {M : ℕ} (P : (Fin 2 → Fin M) → Prop) :
    mean (uniformFinWeight M) (fun a =>
      event (uniformFinWeight M) (fun b => P ![a,b])) =
        ((Finset.univ.filter P).card : ℝ) / (M : ℝ)^2 := by
  have h := average_equiv (finTwoArrowEquiv (Fin M)).symm
    (fun z => truthValue (P z))
  rw [average_prod] at h
  have he : mean (uniformFinWeight M) (fun a =>
      event (uniformFinWeight M) (fun b => P ![a,b])) =
        average (fun z => truthValue (P z)) := by
    simp only [average_eq_mean, finTwoArrowEquiv_symm_apply] at h
    simpa only [average_eq_mean, uniformWeight_fin, event_eq_mean_truthValue] using h
  rw [he]
  simp only [average, truthValue, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

variable {I : Type u} [LinearOrder I] [Fintype I]

/-- All choices of the free coordinate are sampled, including repeated
input labels.  The original alphabet does not enter the parameters. -/
theorem exists_completion_dense_sample_parameters {δ : ℝ} (hδ : 0 < δ) :
    ∃ ℓ : ℕ, ∃ hℓ : 0 < ℓ, ∃ τ : ℝ, 0 < τ ∧
      ∀ M : ℕ, ∀ _hM : 0 < M, ∀ B : Face 3 I → Palette 3 (Fin M), ∀ d : ℝ,
        (∀ e i, ((Finset.univ.filter fun z : Fin 2 → Fin M =>
          Palette.uniformCompletionDegree (B e) i z < d).card : ℝ) ≤ τ * (M : ℝ)^2) →
        ∃ σ : Face 2 I → Fin ℓ → Fin M,
          (sampledGraph hℓ (fun E x => x ∈ (B E).tuples)
            (fun p => σ p.1 p.2)).CompletionDense (d - δ) := by
  obtain ⟨ℓ, hℓ, τ, hτ, hbudget⟩ :=
    exists_relation_sample_parameters (Fintype.card (Face 3 I × Fin 3)) hδ
  refine ⟨ℓ, hℓ, τ, hτ, ?_⟩
  intro M hM B d hB
  let e : Face 3 I × Fin 3 → Fin 3 ↪ Face 2 I :=
    fun t => (completionOrder t.2).trans (facePositions t.1)
  let R : Face 3 I × Fin 3 → Fin M → Fin M → Fin M → Prop :=
    fun t a b c => Fin.insertNth t.2 c ![a,b] ∈ (B t.1).tuples
  let bad : Face 3 I × Fin 3 → Fin M → Fin M → Prop :=
    fun t a b => Palette.uniformCompletionDegree (B t.1) t.2 ![a,b] < d
  have hbad (t : Face 3 I × Fin 3) :
      mean (uniformFinWeight M) (fun a => event (uniformFinWeight M) (bad t a)) ≤ τ := by
    rw [uniform_pair_event_eq_card (fun z => Palette.uniformCompletionDegree (B t.1) t.2 z < d)]
    exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hM) 2)).mpr (hB t.1 t.2)
  have hdegree (t : Face 3 I × Fin 3) (a b : Fin M) (hab : ¬ bad t a b) :
      d ≤ event (uniformFinWeight M) (R t a b) := by
    have hd := le_of_not_gt hab
    rw [Palette.uniformCompletionDegree_eq_mean] at hd
    calc
      d ≤ _ := hd
      _ = event (uniformFinWeight M) (R t a b) := by
        unfold event
        apply congrArg (mean (uniformFinWeight M))
        funext c
        simp only [indicator, R]
        split_ifs <;> rfl
  obtain ⟨σ, hσ⟩ := exists_clean_relation_sample hℓ (fun _ : Face 2 I => uniformFinWeight M)
    (fun _ => isProbabilityWeight_uniformFinWeight hM) e R bad hδ hbad hdegree hbudget
  refine ⟨σ, ?_⟩
  intro E i x
  change Fin 3 → Fin ℓ at x
  have hh := (hσ (E,i) (x (i.succAbove 0)) (x (i.succAbove 1))).2.le
  change d - δ ≤ mean (uniformFinWeight ℓ) (fun c =>
    indicator (sampledPalette (fun E x => x ∈ (B E).tuples) (fun p => σ p.1 p.2) E).tuples
      (Function.update x i c))
  have heq (c : Fin ℓ) :
      R (E,i) (σ (e (E,i) 0) (x (i.succAbove 0)))
          (σ (e (E,i) 1) (x (i.succAbove 1))) (σ (e (E,i) 2) c) ↔
        Function.update x i c ∈
          (sampledPalette (fun E x => x ∈ (B E).tuples) (fun p => σ p.1 p.2) E).tuples := by
    rw [mem_sampledPalette]
    change Fin.insertNth i (σ (facePositions E i) c)
        ![σ (facePositions E (i.succAbove 0)) (x (i.succAbove 0)),
          σ (facePositions E (i.succAbove 1)) (x (i.succAbove 1))] ∈ (B E).tuples ↔
      (fun j => σ (facePositions E j) (Function.update x i c j)) ∈ (B E).tuples
    have hx : Fin.insertNth i (σ (facePositions E i) c)
        ![σ (facePositions E (i.succAbove 0)) (x (i.succAbove 0)),
          σ (facePositions E (i.succAbove 1)) (x (i.succAbove 1))] =
        fun j => σ (facePositions E j) (Function.update x i c j) := by
      apply Fin.insertNth_eq_iff.mpr
      constructor
      · simp only [Function.update_self]
      · funext j
        change _ = σ (facePositions E (i.succAbove j))
          (Function.update x i c (i.succAbove j))
        rw [Function.update_of_ne (Fin.succAbove_ne i j)]
        fin_cases j <;> rfl
    rw [hx]
  have heq' : average (fun c => truthValue
      (R (E,i) (σ (e (E,i) 0) (x (i.succAbove 0)))
          (σ (e (E,i) 1) (x (i.succAbove 1))) (σ (e (E,i) 2) c))) =
      mean (uniformFinWeight ℓ) (fun c =>
        indicator (sampledPalette (fun E x => x ∈ (B E).tuples) (fun p => σ p.1 p.2) E).tuples
          (Function.update x i c)) := by
    rw [average_eq_mean]
    rw [uniformWeight_fin]
    apply congrArg (mean (uniformFinWeight ℓ))
    funext c
    simp only [truthValue, indicator, heq]
    split_ifs <;> rfl
  rwa [heq'] at hh

omit [Fintype I] in
theorem sampledGraph_freeFamily {ι : Type v} {C : ι → Type w}
    {F : ∀ i, KGraph 3 (C i)} {M ℓ : ℕ} (hM : 0 < M) (hℓ : 0 < ℓ)
    (B : Face 3 I → Palette 3 (Fin M)) (σ : Face 2 I → Fin ℓ → Fin M)
    (hB : ReducedGraph.FreeFamily F (ReducedGraph.ofConstituents B hM)) :
    ReducedGraph.FreeFamily F
      (sampledGraph hℓ (fun E x => x ∈ (B E).tuples) (fun p => σ p.1 p.2)) := by
  rintro a ⟨f⟩
  apply hB a
  refine ⟨{ vertexMap := f.vertexMap
            faceColours := fun p => σ p (f.faceColours p)
            map_edge := ?_ }⟩
  intro E hE
  exact (mem_sampledPalette (fun E x => x ∈ (B E).tuples)
    (fun p => σ p.1 p.2) _ _).mp (f.map_edge E hE)

end SingletonTransfer.Cherry.K5Sampling
