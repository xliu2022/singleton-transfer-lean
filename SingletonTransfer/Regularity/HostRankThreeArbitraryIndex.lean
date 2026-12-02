module

public import SingletonTransfer.Regularity.HostRankThreeArbitraryClasses

/-!
# Arbitrary finite old indices for the complete rank-three constructor

Only the input index coordinates are changed. The same final hierarchy is
embedded back into the original host, with genuine coordinate embeddings
into the actual original classes and the original-host source edit budget.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement

universe u v

attribute [local instance] Classical.propDecidable

/-- The arbitrary-positive-class-count constructor in any finite old index
type. Both numerical bounds precede that type and every actual input. -/
theorem exists_host_rankThree_hierarchy_arbitrary_index
    (c M₀ D₀ m t₀ : ℕ) (a : ℕ → ℕ)
    (hc : 0 < c) (hD₀ : 0 < D₀) (hm : 0 < m)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ M₃ : ℕ, 0 < M₃ ∧ M₀ ≤ M₃ ∧ D₀ ∣ M₃ ∧
      ∀ (q : ℕ → ℕ → ℕ), (∀ M t, 0 < q M t) →
        ∀ (η γ σ : ℕ → ℕ → ℝ), (∀ M t, 0 < η M t) →
          (∀ M t, 0 < γ M t) → (∀ M t, 0 < σ M t ∧ σ M t < 1) →
          ∃ U : ℕ, 0 < U ∧ M₃ ≤ U ∧
            ∀ K : ℕ → ℕ → ℕ, ∀ d : ℕ, 0 < d → ∃ N : ℕ, 0 < N ∧
              ∀ n : ℕ, N ≤ n → ∀ (I : Type v) [Fintype I], Fintype.card I = m →
                ∀ (V : I → Type u) [∀ i, Fintype (V i)],
                  (∀ i, Fintype.card (V i) = n) →
                  ∀ (P₀ : Labeling V 1 a) (H : Finset (Sigma V) → Fin c),
                    ∃ (S : PairHostGeometry.{u, max u v} (Sigma V))
                      (τ : S.Index → I) (ι : ∀ j, S.Vertex j ↪ V (τ j)),
                      vertexMap τ ι = S.embedding ∧ Function.Injective (vertexMap τ ι) ∧
                      max m t₀ ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
                      S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) ∧
                      S.DiscardBudget ρ ∧ d ∣ S.order ∧
                      K S.alphabet (Fintype.card S.Index) ≤ S.order ∧
                      S.RankThreeApproximation H M₃ (q S.alphabet (Fintype.card S.Index))
                        (η S.alphabet (Fintype.card S.Index))
                        (γ S.alphabet (Fintype.card S.Index))
                        (σ S.alphabet (Fintype.card S.Index)) ν := by
  classical
  obtain ⟨M₃, hM₃, hmin, hdivM₃, herrors⟩ :=
    exists_host_rankThree_hierarchy_from_any_classes.{u}
      c M₀ D₀ m t₀ a hc hD₀ hm hν hρ
  refine ⟨M₃, hM₃, hmin, hdivM₃, ?_⟩
  intro q hq η γ σ hη hγ hσ
  obtain ⟨U, hU, hM₃U, hbound⟩ := herrors q hq η γ σ hη hγ hσ
  refine ⟨U, hU, hM₃U, ?_⟩
  intro K d hd
  obtain ⟨N, hN, hhost⟩ := hbound K d hd
  refine ⟨N, hN, ?_⟩
  intro n hn I instOldIndex hcard V instOldVertex hsize P₀ H
  let e : Fin m ≃ I := ordinalIndexEquiv hcard
  let emb : (Sigma fun j : Fin m => V (e j)) ≃ Sigma V := Equiv.sigmaCongrLeft e
  obtain ⟨S, τ, ι, hmap, _hinj, hindex, hcomplex, hroot, hdiscard,
    hdiv, horder, hcompletion⟩ := hhost n hn (fun j => V (e j))
      (fun j => hsize (e j)) (P₀.unaryReindex e) (fun E => H (E.image emb))
  have hmap' : vertexMap (fun j => e (τ j)) ι = (S.rehost emb.toEmbedding).embedding := by
    funext x
    have hx := congrFun hmap x
    exact congrArg emb hx
  have hroot' : S.CapturesRoot (fun x =>
      P₀.unaryColour (emb x).1 (emb x).2) := by
    intro j x y
    change P₀.unaryColour (e (S.embedding ⟨j, x⟩).1) (S.embedding ⟨j, x⟩).2 =
      P₀.unaryColour (e (S.embedding ⟨j, y⟩).1) (S.embedding ⟨j, y⟩).2
    simpa only [Labeling.unaryColour_unaryReindex] using hroot j x y
  have hzero : embeddingDiscard emb.toEmbedding = ∅ := by
    ext x
    simp only [mem_embeddingDiscard, Finset.notMem_empty, iff_false, not_not]
    exact emb.surjective x
  have hfirst : ((embeddingDiscard emb.toEmbedding).card : ℝ) ≤
      0 * Fintype.card (Sigma V) := by
    rw [hzero, Finset.card_empty, Nat.cast_zero, zero_mul]
  refine ⟨S.rehost emb.toEmbedding, fun j => e (τ j), ι, hmap',
    hmap'.symm ▸ (S.rehost emb.toEmbedding).embedding.injective,
    hindex, hcomplex, hroot'.rehost emb.toEmbedding, ?_, hdiv, horder,
    hcompletion.rehost emb.toEmbedding⟩
  simpa only [zero_add] using hdiscard.rehost emb.toEmbedding hρ.le hfirst

end SingletonTransfer.Regularity.PairHostGeometry
