module

public import SingletonTransfer.Regularity.TypedEmbedding

/-!
# Proportional counts after removing typed collisions

Subtracting the birthday budget leaves a positive proportion of injective
assignments. Distinct assignments give distinct actual vertex maps and
distinct labelled hypergraph embeddings.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open LocalVertices

universe u v w

attribute [local instance] Classical.propDecidable

variable {J : Type u} {I : Type v} {V : I → Type w}

/-- An actual typed vertex map determines every chosen vertex. -/
theorem typedAssignment_injective (τ : J → I) :
    Function.Injective (typedAssignment (V := V) τ) := by
  intro x y hxy
  funext j
  exact eq_of_heq (Sigma.mk.inj_iff.mp (congrFun hxy j)).2

variable [Fintype J] [DecidableEq J] [∀ i, Fintype (V i)]

omit [DecidableEq J] [∀ i, Fintype (V i)] in
/-- Passing to actual vertex maps preserves the number of assignments. -/
theorem card_image_typedAssignment (τ : J → I) (A : Finset (∀ j, V (τ j))) :
    (A.image (typedAssignment τ)).card = A.card :=
  Finset.card_image_of_injective A (typedAssignment_injective τ)

/-- Subtract the complete collision budget from an actual dense family. -/
theorem card_injective_typedAssignments_ge (τ : J → I) {n : ℕ}
    (hn : 0 < n) (hcard : ∀ i, Fintype.card (V i) = n)
    (A : Finset (∀ j, V (τ j))) {c : ℝ}
    (hA : c * (n : ℝ) ^ Fintype.card J ≤ A.card) :
    (c - ((Fintype.card J).choose 2 : ℝ) / n) * (n : ℝ) ^ Fintype.card J ≤
      ((A.filter fun x => Function.Injective (typedAssignment τ x)).card : ℝ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbad := (div_le_iff₀ (pow_pos hnR (Fintype.card J))).mp
    (card_noninjectiveTypedAssignments_div_le τ hn hcard)
  have hsub : (A.filter fun x => ¬ Function.Injective (typedAssignment τ x)) ⊆
      noninjectiveTypedAssignments (V := V) τ := by
    intro x hx
    exact (mem_noninjectiveTypedAssignments τ x).mpr (Finset.mem_filter.mp hx).2
  have hbadA : ((A.filter fun x => ¬ Function.Injective (typedAssignment τ x)).card : ℝ) ≤
      ((Fintype.card J).choose 2 : ℝ) / n * (n : ℝ) ^ Fintype.card J := by
    have hbadsub : ((A.filter fun x => ¬ Function.Injective (typedAssignment τ x)).card : ℝ) ≤
        (noninjectiveTypedAssignments (V := V) τ).card := by
      exact_mod_cast Finset.card_le_card hsub
    exact hbadsub.trans hbad
  have hsplit : ((A.filter fun x => Function.Injective (typedAssignment τ x)).card : ℝ) +
      ((A.filter fun x => ¬ Function.Injective (typedAssignment τ x)).card : ℝ) = A.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := A)
      (fun x => Function.Injective (typedAssignment τ x))
  nlinarith only [hA, hbadA, hsplit]

/-- Half the density survives when the collision proportion is at most c/2. -/
theorem card_injective_typedAssignments_ge_half (τ : J → I) {n : ℕ}
    (hn : 0 < n) (hcard : ∀ i, Fintype.card (V i) = n)
    (A : Finset (∀ j, V (τ j))) {c : ℝ}
    (hA : c * (n : ℝ) ^ Fintype.card J ≤ A.card)
    (hsmall : ((Fintype.card J).choose 2 : ℝ) / n ≤ c / 2) :
    (c / 2) * (n : ℝ) ^ Fintype.card J ≤
      ((A.filter fun x => Function.Injective (typedAssignment τ x)).card : ℝ) := by
  apply le_trans ?_ (card_injective_typedAssignments_ge τ hn hcard A hA)
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg n) _)

/-- Choose the half-density retention cutoff before the clusters, type map
and actual dense assignment family. -/
theorem exists_injective_typedAssignment_count_bound {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (I : Type v) (V : I → Type w) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) = n) → ∀ τ : J → I,
          ∀ A : Finset (∀ j, V (τ j)), c * (n : ℝ) ^ Fintype.card J ≤ A.card →
            (c / 2) * (n : ℝ) ^ Fintype.card J ≤
              ((A.filter fun x => Function.Injective (typedAssignment τ x)).card : ℝ) := by
  have hc2 : 0 < c / 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (((Fintype.card J).choose 2 : ℝ) / (c / 2) + 1)
  have hratio : (0 : ℝ) ≤ ((Fintype.card J).choose 2 : ℝ) / (c / 2) :=
    div_nonneg (Nat.cast_nonneg _) hc2.le
  have hNpos : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by linarith)
  refine ⟨N, hNpos, ?_⟩
  intro n hn I V _ hcard τ A hA
  have hnpos : 0 < n := hNpos.trans_le hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hratio' : ((Fintype.card J).choose 2 : ℝ) / (c / 2) < n := by linarith
  have hsmall : ((Fintype.card J).choose 2 : ℝ) / n < c / 2 := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hnpos)).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hc2).mp hratio'
  exact card_injective_typedAssignments_ge_half τ hnpos hcard A hA hsmall.le

variable [DecidableEq (Sigma V)] {k : ℕ}

/-- The finite family of actual embeddings produced by a family of good
assignments. Source labels and isolated vertices are retained. -/
def typedEmbeddingFamily (F : KGraph k J) (G : KGraph k (Sigma V)) (τ : J → I)
    (A : Finset (∀ j, V (τ j)))
    (hinj : ∀ x ∈ A, Function.Injective (typedAssignment τ x))
    (hhost : ∀ x ∈ A, ∀ X ∈ F.edges, typedLocalEdge τ (globalRestrict x X) ∈ G.edges) :
    Finset (KGraph.Embedding F G) :=
  A.attach.image fun x =>
    embeddingOfTypedAssignment F G τ x.val (hinj x.val x.property) (hhost x.val x.property)

omit [Fintype J] [DecidableEq J] [∀ i, Fintype (V i)] in
/-- Distinct assignments give distinct labelled embeddings, so there is
no loss when passing from the counted assignments to actual embeddings. -/
theorem card_typedEmbeddingFamily (F : KGraph k J) (G : KGraph k (Sigma V)) (τ : J → I)
    (A : Finset (∀ j, V (τ j)))
    (hinj : ∀ x ∈ A, Function.Injective (typedAssignment τ x))
    (hhost : ∀ x ∈ A, ∀ X ∈ F.edges, typedLocalEdge τ (globalRestrict x X) ∈ G.edges) :
    (typedEmbeddingFamily F G τ A hinj hhost).card = A.card := by
  unfold typedEmbeddingFamily
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro x y hxy
  apply Subtype.ext
  apply typedAssignment_injective τ
  exact congrArg (fun f : KGraph.Embedding F G => f.toFun) hxy

omit [Fintype J] [DecidableEq J] [∀ i, Fintype (V i)] in
/-- Every counted embedding has exactly the prescribed type projection. -/
theorem typedEmbeddingFamily_fst (F : KGraph k J) (G : KGraph k (Sigma V)) (τ : J → I)
    (A : Finset (∀ j, V (τ j)))
    (hinj : ∀ x ∈ A, Function.Injective (typedAssignment τ x))
    (hhost : ∀ x ∈ A, ∀ X ∈ F.edges, typedLocalEdge τ (globalRestrict x X) ∈ G.edges)
    {f : KGraph.Embedding F G} (hf : f ∈ typedEmbeddingFamily F G τ A hinj hhost) :
    ∀ j, (f j).fst = τ j := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
  exact fun _ => rfl

end SingletonTransfer.Regularity.PartiteComplex
