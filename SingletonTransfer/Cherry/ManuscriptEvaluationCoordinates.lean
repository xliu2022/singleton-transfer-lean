module

public import SingletonTransfer.Cherry.ManuscriptObservation
public import SingletonTransfer.Hypergraph.ReverseFaceOrder

/-!
# Literal manuscript coordinates in evaluation models

Only the finite constituent relations are reversed. Pair weights and
pair--external-index evaluations remain the same data. The manuscript
constituent uses `(ij,ik,jk)` and its count is exactly the existing count
of the reversed-relation model.
-/

@[expose] public section

namespace SingletonTransfer.Cherry.EvaluationModel

open WeightedKernel Regularity Finset
open scoped BigOperators

universe u v w
variable {Q : ℕ} {I : Type u} {J : Type v} {X : Type w}
  [LinearOrder I] [LinearOrder J] [Fintype X]

/-- A computable finite permutation, with every pair law and evaluation unchanged. -/
def reverseRelations (M : EvaluationModel Q I X) : EvaluationModel Q I X where
  weight := M.weight
  probability := M.probability
  evaluation := M.evaluation
  relation e := (M.relation e).image (fun t => t ∘ Fin.rev)

theorem reverseRelations_reverseRelations (M : EvaluationModel Q I X) :
    M.reverseRelations.reverseRelations = M := by
  cases M
  simp only [reverseRelations, image_image, Function.comp_def, Fin.rev_rev, image_id']

theorem reverseRelations_reindex (M : EvaluationModel Q I X) (f : J ↪o I) :
    (M.reindex f).reverseRelations = M.reverseRelations.reindex f := rfl

private theorem indicator_reverseRelation (R : Finset (Fin 3 → Fin Q)) (x : Fin 3 → Fin Q) :
    indicator (R.image (fun t => t ∘ Fin.rev)) x = indicator R (x ∘ Fin.rev) := by
  classical
  have hm : x ∈ R.image (fun t => t ∘ Fin.rev) ↔ x ∘ Fin.rev ∈ R := by
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simpa only [Function.comp_def, Fin.rev_rev] using hy
    · intro hx
      exact mem_image.mpr ⟨x ∘ Fin.rev,hx,by funext i; simp only [Function.comp_apply,Fin.rev_rev]⟩
  simp only [indicator,hm]
  split_ifs <;> rfl

noncomputable section

/-- For the increasing triangle `i<j<k`, positions are the pairs `ij,ik,jk`. -/
def manuscriptConstituent (M : EvaluationModel Q I X) (e : Face 3 I) (x : Fin 3 → X) : ℝ :=
  indicator (M.relation e) (fun i =>
    M.evaluation (KGraph.faceTuple e.val e.property (Fin.rev i))
      (e.val.orderEmbOfFin e.property (Fin.rev i)) (x i))

/-- The all-input minimum completion bound, in those same manuscript positions. -/
def ManuscriptCompletionDense (M : EvaluationModel Q I X) (d : ℝ) : Prop :=
  ∀ e, TensorCompletionAtLeast
    (fun i => M.weight (KGraph.faceTuple e.val e.property (Fin.rev i)))
    (M.manuscriptConstituent e) d

theorem constituent_reverseRelations (M : EvaluationModel Q I X)
    (e : Face 3 I) (x : Fin 3 → X) :
    M.reverseRelations.constituent e x = M.manuscriptConstituent e (x ∘ Fin.rev) := by
  unfold constituent reverseRelations
  rw [indicator_reverseRelation]
  rfl

theorem manuscriptConstituent_eq_reverse (M : EvaluationModel Q I X)
    (e : Face 3 I) (x : Fin 3 → X) :
    M.manuscriptConstituent e x = M.reverseRelations.constituent e (x ∘ Fin.rev) := by
  rw [constituent_reverseRelations]
  simp only [Function.comp_def,Fin.rev_rev]

omit [Fintype X] in
private theorem update_reverse (x : Fin 3 → X) (i : Fin 3) (v : X) :
    Function.update x i v ∘ Fin.rev = Function.update (x ∘ Fin.rev) (Fin.rev i) v := by
  simpa only [Fin.rev_rev] using
    Function.update_comp_eq_of_injective x Fin.rev_injective (Fin.rev i) v

private theorem tensorCompletion_reverse_iff (μ : Fin 3 → X → ℝ)
    (f : (Fin 3 → X) → ℝ) (d : ℝ) :
    TensorCompletionAtLeast (fun i => μ (Fin.rev i)) (fun x => f (x ∘ Fin.rev)) d ↔
      TensorCompletionAtLeast μ f d := by
  constructor
  · intro h i x
    have hh := h (Fin.rev i) (x ∘ Fin.rev)
    have he : (x ∘ Fin.rev) ∘ Fin.rev = x := by
      funext j
      exact congrArg (fun a : Fin 3 => x a) (Fin.rev_rev j)
    have hfun : (fun v => f (Function.update (x ∘ Fin.rev) (Fin.rev i) v ∘ Fin.rev)) =
        fun v => f (Function.update x i v) := by
      funext v
      rw [Function.update_comp_eq_of_injective _ Fin.rev_injective i v,he]
    change d ≤ mean (μ (Fin.rev (Fin.rev i)))
      (fun v => f (Function.update (x ∘ Fin.rev) (Fin.rev i) v ∘ Fin.rev)) at hh
    rw [Fin.rev_rev,hfun] at hh
    exact hh
  · intro h i x
    change d ≤ mean (μ (Fin.rev i)) (fun v => f (Function.update x i v ∘ Fin.rev))
    simp_rw [update_reverse]
    exact h (Fin.rev i) (x ∘ Fin.rev)

theorem manuscriptCompletionDense_iff_reverse (M : EvaluationModel Q I X) (d : ℝ) :
    M.ManuscriptCompletionDense d ↔ M.reverseRelations.CompletionDense d := by
  unfold ManuscriptCompletionDense CompletionDense
  apply forall_congr'
  intro e
  have hf : M.manuscriptConstituent e = fun x =>
      M.reverseRelations.constituent e (x ∘ Fin.rev) :=
    funext (manuscriptConstituent_eq_reverse M e)
  rw [hf]
  exact tensorCompletion_reverse_iff (X := X)
    (fun i => M.weight (KGraph.faceTuple e.val e.property i))
    (M.reverseRelations.constituent e) d

/-- The direct count of the original constituent relation on `(ij,ik,jk)`,
with each original pair variable sampled once and reused at every incidence. -/
def manuscriptCountOn {h : ℕ} (M : EvaluationModel Q I X)
    (H : KGraph 3 (Fin h)) (f : Fin h ↪o I) : ℝ :=
  mean (piWeight (fun p : Face 2 (Fin h) => M.weight (Face.map f.toEmbedding p)))
    (fun x => ∏ e : H.edges,
      indicator (M.relation (Face.map f.toEmbedding ⟨e.val,H.uniform e.val e.property⟩))
        (fun i => M.evaluation
          (Face.map f.toEmbedding (KGraph.faceTuple e.val (H.uniform e.val e.property) (Fin.rev i)))
          (f (e.val.orderEmbOfFin (H.uniform e.val e.property) (Fin.rev i)))
          (x (KGraph.faceTuple e.val (H.uniform e.val e.property) (Fin.rev i)))))

theorem countOn_reverseRelations {h : ℕ} (M : EvaluationModel Q I X)
    (H : KGraph 3 (Fin h)) (f : Fin h ↪o I) :
    M.reverseRelations.countOn H f = M.manuscriptCountOn H f := by
  unfold countOn manuscriptCountOn
  apply congrArg (mean _)
  funext x
  apply prod_congr rfl
  intro e _
  dsimp only [reverseRelations]
  rw [indicator_reverseRelation]
  rfl

theorem countOn_reindex {h : ℕ} (M : EvaluationModel Q I X) (f : J ↪o I)
    (H : KGraph 3 (Fin h)) (g : Fin h ↪o J) :
    (M.reindex f).countOn H g = M.countOn H (g.trans f) := by
  unfold countOn
  simp only [reindex,Face.map_comp]
  rfl

theorem manuscriptCountOn_reindex {h : ℕ} (M : EvaluationModel Q I X) (f : J ↪o I)
    (H : KGraph 3 (Fin h)) (g : Fin h ↪o J) :
    (M.reindex f).manuscriptCountOn H g = M.manuscriptCountOn H (g.trans f) := by
  rw [← countOn_reverseRelations,reverseRelations_reindex,countOn_reindex,countOn_reverseRelations]

/-- An explicit check of the named pair and external-vertex positions. -/
theorem manuscriptConstituent_triple {n : ℕ} (M : EvaluationModel Q (Fin n) X)
    (a b c : Fin n) (hab : a < b) (hbc : b < c) (x : Fin 3 → X) :
    M.manuscriptConstituent
      ⟨{a,b,c},Finset.card_triple_eq_three_iff.mpr ⟨hab.ne,(hab.trans hbc).ne,hbc.ne⟩⟩ x =
    indicator (M.relation
      ⟨{a,b,c},Finset.card_triple_eq_three_iff.mpr ⟨hab.ne,(hab.trans hbc).ne,hbc.ne⟩⟩)
      ![M.evaluation ⟨{a,b},Finset.card_pair hab.ne⟩ c (x 0),
        M.evaluation ⟨{a,c},Finset.card_pair (hab.trans hbc).ne⟩ b (x 1),
        M.evaluation ⟨{b,c},Finset.card_pair hbc.ne⟩ a (x 2)] := by
  let f : Fin 3 ↪o Fin n := OrderEmbedding.ofStrictMono ![a,b,c] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals first | exact hab | exact hbc | exact hab.trans hbc)
  have he : ({a,b,c} : Finset (Fin n)).orderEmbOfFin
      (Finset.card_triple_eq_three_iff.mpr ⟨hab.ne,(hab.trans hbc).ne,hbc.ne⟩) = f := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro i
    change ![a,b,c] i ∈ ({a,b,c} : Finset (Fin n))
    fin_cases i <;> simp
  unfold manuscriptConstituent
  apply congrArg (indicator _)
  funext i
  have hp : KGraph.faceTuple {a,b,c}
      (Finset.card_triple_eq_three_iff.mpr ⟨hab.ne,(hab.trans hbc).ne,hbc.ne⟩) (Fin.rev i) =
      KGraph.manuscriptPairTuple a b c hab hbc i :=
    congrFun (KGraph.faceTuple_reverse_three a b c hab hbc) i
  dsimp only
  rw [hp,he]
  fin_cases i <;> rfl

end
end SingletonTransfer.Cherry.EvaluationModel
