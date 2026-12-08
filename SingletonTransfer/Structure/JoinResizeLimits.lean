module

public import SingletonTransfer.Structure.JoinUnequalEditLimits
public import SingletonTransfer.Structure.EditResizeIntersection
public import SingletonTransfer.Structure.EditResizeLimits

/-!
# Resizing data inside an actual finite canonical join

The original data and its resized graph agree exactly on their common
prefix.  The finite unequal-order edit theorem therefore leaves only a
vanishing vertex-reassignment error.  Both joins have the prescribed same
ambient order, and all vertex identifications remain explicit.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter
open scoped Topology BigOperators
attribute [local instance] Classical.propDecidable

universe u v

theorem tendsto_ratio_one_of_common_fraction {d m N : ℕ → ℕ} {b : ℝ}
    (hb : 0 < b) (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun j => (d j : ℝ) / N j) atTop (nhds b))
    (hm : Tendsto (fun j => (m j : ℝ) / N j) atTop (nhds b)) :
    Tendsto (fun j => (m j : ℝ) / d j) atTop (nhds 1) := by
  have h := hm.div hd hb.ne'
  rw [div_self hb.ne'] at h
  apply h.congr'
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
  exact div_div_div_cancel_right₀ (by exact_mod_cast (Nat.ne_of_gt hj) : (N j : ℝ) ≠ 0)
    (m j : ℝ) (d j : ℝ)

/-- Resizing the data by a vanishing proportion and choosing any root orders
with the same limiting masses changes the actual join by vanishing edit distance. -/
theorem tendsto_editDistance_generalJoin_resize
    {r q : ℕ} (hq : r + 3 ≤ q) {b w : ℝ} (hb : 0 < b) (hw : 0 < w)
    {d m N : ℕ → ℕ}
    (R : ℕ → Fin q → Type u) (T : ℕ → Fin q → Type v)
    [∀ j i, Fintype (R j i)] [∀ j i, DecidableEq (R j i)]
    [∀ j i, Fintype (T j i)] [∀ j i, DecidableEq (T j i)]
    (eR : ∀ j, JoinVertex (Fin (d j)) (R j) ≃ Fin (N j))
    (eT : ∀ j, JoinVertex (Fin (m j)) (T j) ≃ Fin (N j))
    (B : ∀ j, KGraph (r + 3) (Fin (d j)))
    (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun j => (d j : ℝ) / N j) atTop (nhds b))
    (hm : Tendsto (fun j => (m j : ℝ) / N j) atTop (nhds b))
    (hR : ∀ i, Tendsto (fun j => (Fintype.card (R j i) : ℝ) / N j) atTop (nhds w))
    (hT : ∀ i, Tendsto (fun j => (Fintype.card (T j i) : ℝ) / N j) atTop (nhds w)) :
    Tendsto (fun j => editDistance ((canonicalJoin (B j) (R j)).relabel (eR j))
      ((canonicalJoin (resizeGraph (B j) (m j)) (T j)).relabel (eT j))) atTop (nhds 0) := by
  have hcard (j : ℕ) : Fintype.card (JoinVertex (Fin (d j)) (R j)) = N j := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (eR j)
  obtain ⟨ε, η, hε, _hη, _hnonneg, hbound⟩ :=
    exists_unequal_canonicalJoin_edit_errors (m := r + 1) (by omega)
      (by simpa only [Fintype.card_fin, Nat.add_assoc] using hq) hw hb
      (fun j => Fin (d j)) (fun j => Fin (m j)) R T
      (fun j => (eT j).trans (eR j).symm)
      (by simpa only [hcard] using hN)
      (by simpa only [Fintype.card_fin, hcard] using hd)
      (by simpa only [Fintype.card_fin, hcard] using hm)
      (fun i => by simpa only [hcard] using hR i)
      (fun i => by simpa only [hcard] using hT i)
      B (fun j => resizeGraph (B j) (m j))
      (fun j => prefixVertices (d j) (m j)) (fun j => prefixVertices (m j) (d j))
      (fun j => by simp only [Fintype.card_fin, card_prefixVertices])
      (fun j => by simp only [Fintype.card_fin, card_prefixVertices, min_comm])
      (fun j => prefixSwap (m j) (d j))
  have heq (j : ℕ) :
      editDistance ((canonicalJoin (B j) (R j)).relabel (eR j))
        ((canonicalJoin (resizeGraph (B j) (m j)) (T j)).relabel (eT j)) =
      editDistance (canonicalJoin (B j) (R j))
        ((canonicalJoin (resizeGraph (B j) (m j)) (T j)).relabel ((eT j).trans (eR j).symm)) := by
    rw [← editDistance_relabel_equiv _ _ (eR j), relabel_comp_equiv]
    congr 1
    congr 1
    ext x
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  apply squeeze_zero' (Eventually.of_forall fun _ => editDistance_nonneg _ _) ?_ hε
  filter_upwards [hbound] with j hj
  rw [heq]
  simpa only [editDistance_resizeGraph_prefix_zero, mul_zero, zero_add] using hj.1

end SingletonTransfer.KGraph
