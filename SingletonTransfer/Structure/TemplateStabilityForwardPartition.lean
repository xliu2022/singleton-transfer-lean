module

public import SingletonTransfer.Structure.TemplateGeneralJoinRealization
public import SingletonTransfer.Structure.TemplateStability
public import SingletonTransfer.Structure.PartitionJoinEquiv

/-!
# Forward fixed-template approximation on actual finite partitions

This is a finite edit argument. The data graph is genuinely near-extremal
and the actual root and data class proportions converge to the prescribed
join masses. No representation theorem for arbitrary limits is assumed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Filter
open scoped Topology BigOperators

attribute [local instance] Classical.propDecidable

universe u v w
variable {k q t : ℕ} {ι : Type u} {C : ι → Type v}

/-- An actual near-extremal data sequence, joined to arbitrary root classes
with the correct proportions, is approximated by the joined fixed list. -/
theorem StableRelativeTo.approximates_generalJoins
    {F : ∀ i, KGraph k (C i)} {T : Fin t → FiniteWeightedTemplate k}
    (hT : StableRelativeTo F T) (hk : 0 < k)
    {b w : ℝ} (hb : 0 < b) (hw : 0 < w) (hmass : b + q*w = 1)
    {D N : ℕ → ℕ} (R : ℕ → Fin q → Type w)
    [∀ j i, Fintype (R j i)] [∀ j i, DecidableEq (R j i)]
    (e : ∀ j, JoinVertex (Fin (D j)) (R j) ≃ Fin (N j))
    (B : ∀ j, KGraph k (Fin (D j))) (hB : NearExtremal F D B)
    (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 b))
    (hr : ∀ i, Tendsto (fun j => (Fintype.card (R j i) : ℝ) / N j) atTop (𝓝 w)) :
    Tendsto (fun j => comparisonDistance
      (fun a => ((T a).join q b w hb hw hmass).realization (N j))
      ((canonicalJoin (B j) (R j)).relabel (e j))) atTop (𝓝 0) := by
  let L j := (canonicalJoin (B j) (R j)).relabel (e j)
  let U j a := (canonicalJoin ((T a).realization (D j)) (R j)).relabel (e j)
  let J j a := ((T a).join q b w hb hw hmass).realization (N j)
  have hdata := hT.2 D B hB
  have hu : Tendsto (fun j => comparisonDistance (U j) (L j)) atTop (𝓝 0) := by
    have hlim := (hd.pow k).mul hdata
    simp only [mul_zero] at hlim
    apply squeeze_zero' (Eventually.of_forall fun _ => comparisonDistance_nonneg _ _) ?_ hlim
    filter_upwards [hB.1.eventually (eventually_ge_atTop 1)] with j hj
    let : Nonempty (Fin (D j)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨a, ha⟩ := exists_comparisonDistance_eq
      (fun a => (T a).realization (D j)) (B j) hT.1
    have hc : Fintype.card (JoinVertex (Fin (D j)) (R j)) = N j :=
      (Fintype.card_congr (e j)).trans (Fintype.card_fin (N j))
    calc
      comparisonDistance (U j) (L j) ≤ editDistance (L j) (U j a) :=
        comparisonDistance_le (U j) (L j) a
      _ = editDistance (canonicalJoin (B j) (R j))
          (canonicalJoin ((T a).realization (D j)) (R j)) := editDistance_relabel_equiv _ _ (e j)
      _ ≤ ((D j : ℝ) / N j)^k * editDistance (B j) ((T a).realization (D j)) := by
        simpa only [Fintype.card_fin, hc] using
          editDistance_canonicalJoin_le (R := R j) (B j) ((T a).realization (D j))
      _ = _ := congrArg (((D j : ℝ) / N j)^k * ·) ha.symm
  have herr : Tendsto (fun j => ∑ a, editDistance (U j a) (J j a)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun a _ =>
      (T a).tendsto_editDistance_generalJoin_realization hk q hb hw hmass
        R e hB.1 hN hd hr)
  apply squeeze_zero (fun _ => comparisonDistance_nonneg _ _)
    (fun j => comparisonDistance_change_comparisons_le (U j) (J j) (L j) hT.1)
  simpa only [zero_add] using hu.add herr

namespace TemplatePartition

variable {N : ℕ}

def dataEquiv (label : Fin N → Option (Fin q)) :
    labelFiber label none ≃ Fin (labelFiber label none).card :=
  Finset.equivFinOfCardEq rfl

def joinEquiv (label : Fin N → Option (Fin q)) :
    JoinVertex (Fin (labelFiber label none).card) (fun i => labelFiber label (some i)) ≃ Fin N :=
  (joinDataEquiv (dataEquiv label).symm).trans (partitionVertexEquiv label)

theorem canonicalJoin_data_relabel (label : Fin N → Option (Fin q))
    (B : KGraph k (labelFiber label none)) :
    (canonicalJoin (B.relabel (dataEquiv label))
      (fun i => labelFiber label (some i))).relabel (joinEquiv label) =
        partitionJoinOn label B := by
  rw [canonicalJoin_relabel_data, relabel_comp_equiv]
  have he : (joinDataEquiv (dataEquiv label)).trans (joinEquiv label) =
      partitionVertexEquiv label := by
    ext x
    cases x <;> simp [joinEquiv, joinDataEquiv]
  rw [he, canonicalJoin_partitionVertexEquiv]

end TemplatePartition

/-- The same finite argument on an actual partition of the original vertex
set. The data subtype is explicitly relabelled, preserving its entire graph. -/
theorem StableRelativeTo.approximates_partitionJoins
    {F : ∀ i, KGraph k (C i)} {T : Fin t → FiniteWeightedTemplate k}
    (hT : StableRelativeTo F T) (hk : 0 < k)
    {b w : ℝ} (hb : 0 < b) (hw : 0 < w) (hmass : b + q*w = 1)
    {N : ℕ → ℕ} (label : ∀ j, Fin (N j) → Option (Fin q))
    (B : ∀ j, KGraph k (labelFiber (label j) none))
    (hD : Tendsto (fun j => (labelFiber (label j) none).card) atTop atTop)
    (hfree : ∀ j, HomFreeFamily F (B j))
    (hdensity : Tendsto (fun j => (B j).uniformValue) atTop (𝓝 (OrdinaryDensity.density F)))
    (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun j => ((labelFiber (label j) none).card : ℝ) / N j) atTop (𝓝 b))
    (hr : ∀ i, Tendsto (fun j => ((labelFiber (label j) (some i)).card : ℝ) / N j) atTop (𝓝 w)) :
    Tendsto (fun j => comparisonDistance
      (fun a => ((T a).join q b w hb hw hmass).realization (N j))
      (partitionJoinOn (label j) (B j))) atTop (𝓝 0) := by
  let D j := (labelFiber (label j) none).card
  let B' j := (B j).relabel (TemplatePartition.dataEquiv (label j))
  have hB : NearExtremal F D B' := by
    refine ⟨hD, ?_, ?_⟩
    · intro j i h
      obtain ⟨f⟩ := h
      exact hfree j i ⟨(relabelInverseEmbedding (B j)
        (TemplatePartition.dataEquiv (label j))).toHom.comp f.toHom⟩
    · simpa only [B', uniformValue_relabel_equiv] using hdensity
  have h := hT.approximates_generalJoins hk hb hw hmass
    (fun j i => labelFiber (label j) (some i))
    (fun j => TemplatePartition.joinEquiv (label j)) B' hB hN hd
    (by simpa only [Fintype.card_coe] using hr)
  simpa only [B', TemplatePartition.canonicalJoin_data_relabel] using h

end SingletonTransfer.Structure
