module

public import SingletonTransfer.Regularity.StrongShadowCounting
public import SingletonTransfer.Regularity.TypedEmbedding

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.PartiteComplex
open scoped BigOperators

attribute [local instance] Classical.propDecidable

private def oneEdgeWithIsolate : KGraph 3 (Fin 4) where
  edges := {{0, 1, 2}}
  uniform e he := by
    have heq : e = ({0, 1, 2} : Finset (Fin 4)) := Finset.mem_singleton.mp he
    subst e
    decide

private theorem oneEdge_shadow (j : ℕ) :
    shadowFaces oneEdgeWithIsolate j = ({0, 1, 2} : Finset (Fin 4)).powersetCard j := by
  ext Y
  simp only [mem_shadowFaces, oneEdgeWithIsolate, Finset.mem_singleton,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨hc, e, he, hY⟩
    exact ⟨he ▸ hY, hc⟩
  · rintro ⟨hY, hc⟩
    exact ⟨hc, _, rfl, hY⟩

-- One triple with an isolated fourth vertex has three prescribed pairs, not six.
example : (shadowFaces oneEdgeWithIsolate 2).card = 3 := by
  rw [oneEdge_shadow, Finset.card_powersetCard]
  norm_num

-- The exact lower-density factor is d₂³, while all four vertex choices remain.
example (d : ℕ → ℝ) (h1 : d 1 = 1) (n : ℕ) :
    (∏ Y ∈ lowerShadow oneEdgeWithIsolate, d Y.card) *
        (Fintype.card (Fin 4 → Fin n) : ℝ) = d 2 ^ 3 * (n : ℝ) ^ 4 := by
  rw [prod_lowerShadow_by_card_from_two oneEdgeWithIsolate d h1]
  norm_num [oneEdge_shadow, Fintype.card_fun]
