module

public import SingletonTransfer.Regularity.HostHierarchyConstructionAllRanks
public import SingletonTransfer.Regularity.RankHostGeometryRehost

/-!
# Unconditional successful rank geometries on arbitrary original hosts

The all-rank construction and actual source stopping are applied to one
initial class equal to the entire original host. The harmless singleton
index is then removed by an actual equivalence. The resulting source is
literally the supplied original-host function, and the complexity bound
is fixed before every terminal size and divisibility request.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition VertexRefinement

universe u

attribute [local instance] Classical.propDecidable

/-- Every sufficiently large original host admits an actual successful
rank-(r+2) source geometry, with all schedules evaluated on its own final
alphabet and number of retained classes. No construction oracle remains. -/
theorem exists_original_host_rank_source_stabilization
    (r : ℕ) (hr : 1 ≤ r) (c t₀ : ℕ) (hc : 0 < c)
    (q : (ℕ → ℕ) → ℕ → ℕ) (hq : ∀ b t, 0 < q b t)
    (δ : (ℕ → ℕ) → ℕ → ℕ → ℝ) (hδ : ∀ b t j, 0 < δ b t j)
    (γ : (ℕ → ℕ) → ℕ → ℝ) (hγ : ∀ b t, 0 < γ b t)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ U : ℕ, 0 < U ∧
      ∀ K : (ℕ → ℕ) → ℕ → ℕ, ∀ d : ℕ, 0 < d →
        ∃ N : ℕ, 0 < N ∧
          ∀ (Host : Type u) [Fintype Host] [DecidableEq Host],
            N ≤ Fintype.card Host → ∀ H : Finset Host → Fin c,
              ∃ S : RankHostGeometry.{u, u} r Host,
                t₀ ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
                S.Good (q S.alphabet (Fintype.card S.Index))
                  (δ S.alphabet (Fintype.card S.Index)) (1 / 2) ∧
                S.DiscardBudget ρ ∧ d ∣ S.order ∧
                K S.alphabet (Fintype.card S.Index) ≤ S.order ∧
                S.SourceSuccess H (q S.alphabet (Fintype.card S.Index))
                  (γ S.alphabet (Fintype.card S.Index)) ν := by
  classical
  obtain ⟨U, hU, hhost⟩ := exists_host_rank_source_stabilization_of_construction.{u}
    (hostHierarchyConstruction_allRanks r hr) c 1 t₀ (fun _ => 1)
      hc (by decide) q hq δ hδ γ hγ hν hρ
  refine ⟨U, hU, ?_⟩
  intro K d hd
  obtain ⟨N, hN, hrun⟩ := hhost K d hd
  refine ⟨N, hN, ?_⟩
  intro Host instHostFintype instHostDecEq hsize H
  let V : Fin 1 → Type u := fun _ => Host
  let e : Sigma V ≃ Host :=
    { toFun := fun x => x.2
      invFun := fun x => ⟨0, x⟩
      left_inv := fun x => by
        rcases x with ⟨i, x⟩
        have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
        subst i
        rfl
      right_inv := fun _ => rfl }
  let instInitialHostDecEq : DecidableEq (Sigma V) :=
    fun a b => @Sigma.instDecidableEqSigma (Fin 1) V
      (Classical.decEq _) (fun _ => Classical.decEq _) a b
  obtain ⟨S, _τ, _ι, _hmap, _hinj, hindex, hcomplex, hgood, _hroot,
    hdiscard, hdiv, horder, hsuccess⟩ :=
    hrun (Fintype.card Host) hsize (Fin 1) (by simp) V (fun _ => rfl)
      (Labeling.rankOne V rfl) (fun E => H (E.image e))
  have hzero : embeddingDiscard e.toEmbedding = ∅ := by
    ext x
    simp only [mem_embeddingDiscard, Finset.notMem_empty, iff_false, not_not]
    exact e.surjective x
  have hfirst : ((embeddingDiscard e.toEmbedding).card : ℝ) ≤
      0 * Fintype.card Host := by
    rw [hzero, Finset.card_empty, Nat.cast_zero, zero_mul]
  refine ⟨S.rehost e.toEmbedding, (Nat.le_max_right _ _).trans hindex,
    hcomplex, hgood.rehost e.toEmbedding, ?_, hdiv, horder,
    hsuccess.rehost e.toEmbedding⟩
  simpa only [zero_add] using hdiscard.rehost e.toEmbedding hρ.le hfirst

end SingletonTransfer.Regularity.RankHostGeometry
