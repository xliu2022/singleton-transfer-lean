module

public import SingletonTransfer.Cherry.UniformConstituentTensor
public import SingletonTransfer.Cherry.QuantitativeTensorCriterion
public import SingletonTransfer.Reduced.SourceComposition
public import SingletonTransfer.Palette.FaceFamily

/-!
# A robust cherry reduced criterion

Only a small fraction of input pairs may have insufficient completion
degree. Filling their lines creates a fully dense tensor; the uniform
positive count margin dominates its actual error, giving a copy in the
original reduced graph. The tolerance precedes every constituent alphabet.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open WeightedKernel Regularity ReducedGraph
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

theorem exists_reduced_embedding_of_few_low_completions
    {ι : Type u} [Fintype ι] (r : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (r i + 2)))
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd1 : d ≤ 1)
    (hd : DirectedDensity.density (fun i => (F i).facePalette) < d) :
    ∃ α : ℝ, 0 < α ∧ ∃ n : ℕ, 3 ≤ n ∧
      ∀ M : ℕ, ∀ hM : 0 < M, ∀ C : Face 3 (Fin n) → Palette 3 (Fin M),
        (∀ e i, ((Finset.univ.filter fun a : Fin 2 → Fin M =>
          Palette.uniformCompletionDegree (C e) i a < d).card : ℝ) ≤ α * (M : ℝ) ^ 2) →
        ∃ i, Nonempty (ReducedGraph.Embedding (F i) (ofConstituents C hM)) := by
  obtain ⟨c, hc, n, hn, hcount⟩ := exists_uniform_tensor_count_above_directed.{0,u} r F hF hd
  let E := ∑ i, (F i).edges.card
  let α := c / (6 * ((E : ℝ) + 1))
  have hα : 0 < α := by dsimp only [α]; positivity
  have hsmall : (E : ℝ) * (3 * α) < c := by
    have heq : 6 * ((E : ℝ) + 1) * α = c := by dsimp only [α]; field_simp
    have hpos : 0 ≤ (E : ℝ) * α := mul_nonneg (Nat.cast_nonneg E) hα.le
    nlinarith only [heq, hα, hpos]
  refine ⟨α, hα, n, hn, ?_⟩
  intro M hM C hbad
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let T := constituentTensor (fun e => (C e).fillCompletionLines d) hM
  obtain ⟨i, f, hif⟩ := hcount (Fin M) T (filled_constituentTensor_dense C hM hd1)
  let W := fun e : Face 3 (Fin n) => indicator (C e).tuples
  have hW : ∀ e x, W e x ∈ Set.Icc (0 : ℝ) 1 := by
    intro e x
    dsimp only [W, indicator]
    split_ifs <;> norm_num
  have hcut (e : Face 3 (Fin n)) :
      ProductCutBound (fun j => T.weight (KGraph.faceTuple e.val e.property j))
        (fun x => T.tensor e x - W e x) (3 * α) :=
    Palette.fillCompletionLines_productCutBound (C e) hM (hbad e)
  have herr := T.abs_count_sub_le W hW hcut (F i) f
  change |T.count (F i) f - (constituentTensor C hM).count (F i) f| ≤
    ((F i).edges.card : ℝ) * (3 * α) at herr
  have hEi : ((F i).edges.card : ℝ) ≤ E := by
    exact_mod_cast Finset.single_le_sum (f := fun j => (F j).edges.card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have herror := (mul_le_mul_of_nonneg_right hEi (by positivity : 0 ≤ 3 * α)).trans_lt hsmall
  refine ⟨i, embedding_of_constituentTensor_count_pos C hM (F i) f ?_⟩
  linarith only [hif, (abs_le.mp herr).2, herror]

theorem exists_reduced_embedding_of_few_low_completions_order
    {ι : Type u} [Fintype ι] (h : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (h i)))
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd1 : d ≤ 1)
    (hd : DirectedDensity.density (fun i => (F i).facePalette) < d) :
    ∃ α : ℝ, 0 < α ∧ ∃ n : ℕ, 3 ≤ n ∧
      ∀ M : ℕ, ∀ hM : 0 < M, ∀ C : Face 3 (Fin n) → Palette 3 (Fin M),
        (∀ e i, ((Finset.univ.filter fun a : Fin 2 → Fin M =>
          Palette.uniformCompletionDegree (C e) i a < d).card : ℝ) ≤ α * (M : ℝ) ^ 2) →
        ∃ i, Nonempty (ReducedGraph.Embedding (F i) (ofConstituents C hM)) := by
  have hh (i : ι) : 2 ≤ h i := by
    obtain ⟨e, he⟩ := hF i
    have hc := Finset.card_le_univ e
    rw [(F i).uniform e he, Fintype.card_fin] at hc
    omega
  obtain ⟨r, hr⟩ : ∃ r : ι → ℕ, h = fun i => r i + 2 := by
    refine ⟨fun i => h i - 2, funext fun i => ?_⟩
    exact (Nat.sub_add_cancel (hh i)).symm
  subst h
  exact exists_reduced_embedding_of_few_low_completions r F hF hd1 hd

theorem exists_reduced_embedding_of_few_low_completions_faceFamily
    {ι : Type u} [Fintype ι] {V : ι → Type v} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (F : ∀ i, KGraph 3 (V i))
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd1 : d ≤ 1)
    (hd : DirectedDensity.density (Palette.FaceFamily.palette F) < d) :
    ∃ α : ℝ, 0 < α ∧ ∃ n : ℕ, 3 ≤ n ∧
      ∀ M : ℕ, ∀ hM : 0 < M, ∀ C : Face 3 (Fin n) → Palette 3 (Fin M),
        (∀ e i, ((Finset.univ.filter fun a : Fin 2 → Fin M =>
          Palette.uniformCompletionDegree (C e) i a < d).card : ℝ) ≤ α * (M : ℝ) ^ 2) →
        ∃ i, Nonempty (ReducedGraph.Embedding (F i) (ofConstituents C hM)) := by
  let H (j : Palette.FaceFamily.Index F) := (F j.1).relabel j.2
  have hH (j : Palette.FaceFamily.Index F) : (H j).edges.Nonempty := by
    simpa only [H, KGraph.relabel, Finset.image_nonempty] using hF j.1
  obtain ⟨α, hα, n, hn, hforce⟩ := exists_reduced_embedding_of_few_low_completions_order
    (fun j : Palette.FaceFamily.Index F => Fintype.card (V j.1)) H hH hd1 hd
  refine ⟨α, hα, n, hn, ?_⟩
  intro M hM C hbad
  obtain ⟨j, ⟨e⟩⟩ := hforce M hM C hbad
  exact ⟨j.1, ⟨e.precomp ((F j.1).relabelEmbedding j.2)⟩⟩

end SingletonTransfer.Cherry
