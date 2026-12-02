module

public import SingletonTransfer.Regularity.HostRankThreeHierarchy
public import SingletonTransfer.Regularity.EqualHostSubdivision
public import SingletonTransfer.Regularity.ParentEmbeddingFactorization

/-!
# Complete rank-three hierarchies from any positive old class count

Numerical equal subdivision removes the minimum input-class requirement.
Its child count is fixed before the host and its remainder is paid by a
later old-order threshold. Thus raw colour complexity may enlarge the
number of preliminary slices without imposing a new condition on the old
class count. The final complexity bound still precedes every requested
terminal order and divisibility parameter.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement WeightedKernel FacePartition

universe u

attribute [local instance] Classical.propDecidable

/-- Arbitrary actual root colours and a complete hierarchy from every
positive old class count. The requested class floor has no relation to
the source alphabet or to the number of original classes. -/
theorem exists_host_rankThree_hierarchy_root_from_any_classes
    (c M₃ b m t₀ : ℕ) (hc : 0 < c) (hM₃ : 0 < M₃) (hm : 0 < m)
    (q : ℕ → ℕ → ℕ) (hq : ∀ M t, 0 < q M t)
    (η γ σ : ℕ → ℕ → ℝ) (hη : ∀ M t, 0 < η M t)
    (hγ : ∀ M t, 0 < γ M t) (hσ : ∀ M t, 0 < σ M t ∧ σ M t < 1)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ U : ℕ, 0 < U ∧ M₃ ≤ U ∧
      ∀ K : ℕ → ℕ → ℕ, ∀ d : ℕ, 0 < d → ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n → ∀ (V : Fin m → Type u) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (f : Sigma V → Fin b) (H : Finset (Sigma V) → Fin c),
            ∃ S : PairHostGeometry.{u, u} (Sigma V),
              max m t₀ ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
              S.CapturesRoot f ∧ S.DiscardBudget ρ ∧ d ∣ S.order ∧
              K S.alphabet (Fintype.card S.Index) ≤ S.order ∧
              S.RankThreeApproximation H M₃ (q S.alphabet (Fintype.card S.Index))
                (η S.alphabet (Fintype.card S.Index))
                (γ S.alphabet (Fintype.card S.Index))
                (σ S.alphabet (Fintype.card S.Index)) (ν + 2 * c / M₃) := by
  classical
  obtain ⟨m₀, hm₀, hclasses⟩ := exists_host_rankThree_hierarchy_bound.{u}
    c M₃ (fun _ => b) hc hM₃ q hq η γ σ hη hγ hσ hν
      (show 0 < ρ / 2 by positivity)
  let s := max 1 (max m₀ t₀)
  have hs : 0 < s := Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)
  have hm₀s : m₀ ≤ s := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have ht₀s : t₀ ≤ s := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  have hsms : s ≤ m * s := by nlinarith
  have hfloor : max m t₀ ≤ m * s := max_le (by nlinarith) (ht₀s.trans hsms)
  obtain ⟨U, hU, hM₃U, hbound⟩ := hclasses (m * s) (hm₀s.trans hsms)
  refine ⟨U, hU, hM₃U, ?_⟩
  intro K d hd
  obtain ⟨L, _hL, hinner⟩ := hbound K d hd
  obtain ⟨N, hN, hthreshold⟩ := exists_equalSubdivision_threshold s L hs
    (show 0 < ρ / 2 by positivity)
  refine ⟨N, hN, ?_⟩
  intro n hn V instAnyClassVertex hsize f H
  let W := EqualSubdivisionVertex.{u} m s n
  let emb : Sigma W ↪ Sigma V := equalSubdivisionEmbedding (K := s) hsize
  let P : Labeling W 1 (fun _ => b) :=
    Labeling.ofUnaryColour (fun j x => f (emb ⟨j, x⟩))
  obtain ⟨S, hindex, hcomplex, hroot, hdiscard, hdiv, horder, hcompletion⟩ :=
    hinner (n / s) (hthreshold n hn).1 W
      (fun j => card_equalSubdivisionVertex m s n j) P (fun E => H (E.image emb))
  have hroot' : S.CapturesRoot (fun x => f (emb x)) := by
    intro j x y
    simpa only [P, Labeling.unaryColour_ofUnaryColour] using hroot j x y
  have hfirst : ((embeddingDiscard emb).card : ℝ) ≤ (ρ / 2) * Fintype.card (Sigma V) :=
    equalSubdivision_discard_le hs hsize (hthreshold n hn).2
  refine ⟨S.rehost emb, hfloor.trans hindex, hcomplex, hroot'.rehost emb, ?_,
    hdiv, horder, hcompletion.rehost emb⟩
  simpa only [add_halves] using hdiscard.rehost emb (show 0 ≤ ρ / 2 by positivity) hfirst

/-- The top alphabet is selected before all final error schedules even
when the original class count is an arbitrary positive integer. -/
theorem exists_host_rankThree_hierarchy_root_from_any_classes_before_errors
    (c M₀ D₀ b m t₀ : ℕ) (hc : 0 < c) (hD₀ : 0 < D₀) (hm : 0 < m)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ M₃ : ℕ, 0 < M₃ ∧ M₀ ≤ M₃ ∧ D₀ ∣ M₃ ∧
      ∀ (q : ℕ → ℕ → ℕ), (∀ M t, 0 < q M t) →
        ∀ (η γ σ : ℕ → ℕ → ℝ), (∀ M t, 0 < η M t) →
          (∀ M t, 0 < γ M t) → (∀ M t, 0 < σ M t ∧ σ M t < 1) →
          ∃ U : ℕ, 0 < U ∧ M₃ ≤ U ∧
            ∀ K : ℕ → ℕ → ℕ, ∀ d : ℕ, 0 < d → ∃ N : ℕ, 0 < N ∧
              ∀ n : ℕ, N ≤ n → ∀ (V : Fin m → Type u) [∀ i, Fintype (V i)],
                (∀ i, Fintype.card (V i) = n) →
                ∀ (f : Sigma V → Fin b) (H : Finset (Sigma V) → Fin c),
                  ∃ S : PairHostGeometry.{u, u} (Sigma V),
                    max m t₀ ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
                    S.CapturesRoot f ∧ S.DiscardBudget ρ ∧ d ∣ S.order ∧
                    K S.alphabet (Fintype.card S.Index) ≤ S.order ∧
                    S.RankThreeApproximation H M₃ (q S.alphabet (Fintype.card S.Index))
                      (η S.alphabet (Fintype.card S.Index))
                      (γ S.alphabet (Fintype.card S.Index))
                      (σ S.alphabet (Fintype.card S.Index)) ν := by
  obtain ⟨M₃, hM₃, hmin, hdivM₃, hbudget, _⟩ :=
    exists_colourPacking_parameters_divisible c M₀ D₀ hD₀
      (show 0 < ν / 2 by positivity)
  have hratio : (2 * c / M₃ : ℝ) ≤ ν / 2 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hM₃)).mpr
    simpa only [mul_comm (ν / 2)] using hbudget
  refine ⟨M₃, hM₃, hmin, hdivM₃, ?_⟩
  intro q hq η γ σ hη hγ hσ
  obtain ⟨U, hU, hM₃U, hbound⟩ := exists_host_rankThree_hierarchy_root_from_any_classes.{u}
    c M₃ b m t₀ hc hM₃ hm q hq η γ σ hη hγ hσ
      (show 0 < ν / 2 by positivity) hρ
  refine ⟨U, hU, hM₃U, ?_⟩
  intro K d hd
  obtain ⟨N, hN, hhost⟩ := hbound K d hd
  refine ⟨N, hN, ?_⟩
  intro n hn V instAnyBeforeErrorsVertex hsize f H
  obtain ⟨S, hindex, hcomplex, hroot, hdiscard, hdiv, horder, hcompletion⟩ :=
    hhost n hn V hsize f H
  exact ⟨S, hindex, hcomplex, hroot, hdiscard, hdiv, horder,
    hcompletion.mono le_rfl le_rfl le_rfl (by linarith only [hratio])⟩

/-- For arbitrary original unary data, every final class lies in one
original parent. The resulting parent map and coordinate embeddings factor
the very same host embedding used by the full hierarchy and source budget. -/
theorem exists_host_rankThree_hierarchy_from_any_classes
    (c M₀ D₀ m t₀ : ℕ) (a : ℕ → ℕ)
    (hc : 0 < c) (hD₀ : 0 < D₀) (hm : 0 < m)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ M₃ : ℕ, 0 < M₃ ∧ M₀ ≤ M₃ ∧ D₀ ∣ M₃ ∧
      ∀ (q : ℕ → ℕ → ℕ), (∀ M t, 0 < q M t) →
        ∀ (η γ σ : ℕ → ℕ → ℝ), (∀ M t, 0 < η M t) →
          (∀ M t, 0 < γ M t) → (∀ M t, 0 < σ M t ∧ σ M t < 1) →
          ∃ U : ℕ, 0 < U ∧ M₃ ≤ U ∧
            ∀ K : ℕ → ℕ → ℕ, ∀ d : ℕ, 0 < d → ∃ N : ℕ, 0 < N ∧
              ∀ n : ℕ, N ≤ n → ∀ (V : Fin m → Type u) [∀ i, Fintype (V i)],
                (∀ i, Fintype.card (V i) = n) →
                ∀ (P₀ : Labeling V 1 a) (H : Finset (Sigma V) → Fin c),
                  ∃ (S : PairHostGeometry.{u, u} (Sigma V))
                    (τ : S.Index → Fin m) (ι : ∀ j, S.Vertex j ↪ V (τ j)),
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
    exists_host_rankThree_hierarchy_root_from_any_classes_before_errors.{u}
      c M₀ D₀ (m * a 1) m t₀ hc hD₀ hm hν hρ
  refine ⟨M₃, hM₃, hmin, hdivM₃, ?_⟩
  intro q hq η γ σ hη hγ hσ
  obtain ⟨U, hU, hM₃U, hbound⟩ := herrors q hq η γ σ hη hγ hσ
  refine ⟨U, hU, hM₃U, ?_⟩
  intro K d hd
  obtain ⟨N, hN, hhost⟩ := hbound K d hd
  refine ⟨N, hN, ?_⟩
  intro n hn V instAnyUnaryVertex hsize P₀ H
  let f : Sigma V → Fin (m * a 1) :=
    fun x => finProdFinEquiv (x.1, P₀.unaryColour x.1 x.2)
  obtain ⟨S, hindex, hcomplex, hroot, hdiscard, hdiv, horder, hcompletion⟩ :=
    hhost n hn V hsize f H
  have hparent : ∀ j (x y : S.Vertex j),
      (S.embedding ⟨j, x⟩).1 = (S.embedding ⟨j, y⟩).1 := by
    intro j x y
    exact congrArg Prod.fst (finProdFinEquiv.injective (hroot j x y))
  have hunary : S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) := by
    intro j x y
    exact congrArg Prod.snd (finProdFinEquiv.injective (hroot j x y))
  let instRetainedNonempty : ∀ j, Nonempty (S.Vertex j) := fun j =>
    Fintype.card_pos_iff.mp (by rw [S.class_card j]; exact S.order_pos)
  obtain ⟨τ, ι, hmap, hinj⟩ := exists_vertexMap_of_parent_constancy S.embedding hparent
  exact ⟨S, τ, ι, hmap, hinj, hindex, hcomplex, hunary, hdiscard, hdiv, horder, hcompletion⟩

end SingletonTransfer.Regularity.PairHostGeometry
