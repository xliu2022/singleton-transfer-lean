module

public import SingletonTransfer.Regularity.StrongTypedCounting
public import SingletonTransfer.Hypergraph.EdgeDensity

/-! Two repeated-type positions give at least two distinct labelled embeddings. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase22TypedCountChecks

open LocalVertices PartiteComplex

attribute [local instance] Classical.propDecidable

example : ∃ E : Finset (KGraph.Embedding (KGraph.empty 2 (Fin 2))
    (KGraph.empty 2 (Sigma (fun _ : Unit => Fin 2)))),
    (2 : ℝ) ≤ E.card ∧ ∀ f ∈ E, ∀ j, (f j).fst = () := by
  let τ : Fin 2 → Unit := fun _ => ()
  let A := (Finset.univ : Finset (Fin 2 → Fin 2)).filter fun x =>
    Function.Injective (typedAssignment (V := fun _ : Unit => Fin 2) τ x)
  have hcount : (2 : ℝ) ≤ A.card := by
    have h := card_injective_typedAssignments_ge_half (V := fun _ : Unit => Fin 2)
      τ (by decide : 0 < 2) (fun _ => Fintype.card_fin 2) Finset.univ (c := 1)
      (by norm_num) (by norm_num)
    norm_num only [Fintype.card_fin, Nat.cast_ofNat, pow_two, one_div,
      one_mul, div_mul_eq_mul_div] at h
    convert h using 1
    norm_num
    congr 1
    ext x
    simp only [A, Finset.mem_filter]
  have hinj : ∀ x ∈ A,
      Function.Injective (typedAssignment (V := fun _ : Unit => Fin 2) τ x) :=
    fun _ hx => (Finset.mem_filter.mp hx).2
  have hhost : ∀ x ∈ A, ∀ X ∈ (KGraph.empty 2 (Fin 2)).edges,
      typedLocalEdge (V := fun _ : Unit => Fin 2) τ (globalRestrict x X) ∈
        (KGraph.empty 2 (Sigma (fun _ : Unit => Fin 2))).edges := by
    simp [KGraph.empty]
  refine ⟨typedEmbeddingFamily _ _ τ A hinj hhost, ?_, ?_⟩
  · rw [card_typedEmbeddingFamily]
    exact hcount
  · exact fun _ hf => typedEmbeddingFamily_fst _ _ τ A hinj hhost hf

end SingletonTransfer.Regularity.Phase22TypedCountChecks
