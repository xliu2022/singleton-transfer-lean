module

public import SingletonTransfer.Regularity.RankHostGeometry

/-!
# Finite complexity of an actual arbitrary-rank geometry repair

The repaired outside alphabet is exactly the old outside alphabet plus
the true raw face profiles. The bounded raw labels therefore yield the
explicit size bound using the actual number of old crossing faces.
No information about the discarded part of the old partition is removed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {Host : Type v} [DecidableEq Host]
  (S : RankHostGeometry.{u, v} r Host)
  (A : FacePartition (r + 2) S.Index S.Vertex)
  {J : Type} [Fintype J] [LinearOrder J] {W : J → Type u}
  [∀ j, Fintype (W j)]
  (a : ℕ → ℕ) (h : ℕ)
  (ha : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j)
  (han : ∀ j, j ∉ Finset.Icc 2 (r + 1) → a j = 1)
  (hh : 0 < h) (hJ : 0 < Fintype.card J)
  (hsize : ∀ j, Fintype.card (W j) = h)
  (τ : J → S.Index) (ι : ∀ j, W j ↪ S.Vertex (τ j))
  (hinj : Function.Injective (vertexMap τ ι))
  (Q : Labeling W (r + 1) a)

/-- The exact outside alphabet is bounded by the actual old crossing
face count and one raw alphabet entry on each codimension-one face. -/
theorem outside_card_repair_le {T : ℕ} (hA : ∀ X, A.size X ≤ T) :
    Fintype.card (S.repair A a h ha han hh hJ hsize τ ι hinj Q).Outside ≤
      Fintype.card S.Outside +
        (Fintype.card S.Index).choose (r + 2) * T ^ (r + 2) := by
  change Fintype.card (S.Outside ⊕ (Σ e : Face (r + 2) S.Index, A.Profile e)) ≤ _
  rw [Fintype.card_sum, Fintype.card_sigma]
  apply Nat.add_le_add_left
  calc
    ∑ e : Face (r + 2) S.Index, Fintype.card (A.Profile e) ≤
        ∑ _e : Face (r + 2) S.Index, T ^ (r + 2) := by
      apply Finset.sum_le_sum
      intro e _
      rw [A.profile_card e]
      calc
        _ ≤ ∏ _j : Fin (r + 2), T := Finset.prod_le_prod (fun j _ => hA _)
        _ = T ^ (r + 2) := by simp
    _ = (Fintype.card S.Index).choose (r + 2) * T ^ (r + 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.cast_id, Face.card]

/-- Bounds on the actual child count and active new alphabet control
every coordinate of the repaired geometry. -/
theorem complexity_repair_le {T U M : ℕ} (hA : ∀ X, A.size X ≤ T)
    (hcount : Fintype.card J ≤ U)
    (halphabet : ∀ j ∈ Finset.Icc 2 (r + 1), a j ≤ M) :
    (S.repair A a h ha han hh hJ hsize τ ι hinj Q).complexity ≤
      max U (max (Fintype.card S.Outside +
        (Fintype.card S.Index).choose (r + 2) * T ^ (r + 2)) M) := by
  apply max_le_max hcount
  apply max_le_max (S.outside_card_repair_le A a h ha han hh hJ hsize τ ι hinj Q hA)
  exact Finset.sup_le halphabet

end SingletonTransfer.Regularity.RankHostGeometry
