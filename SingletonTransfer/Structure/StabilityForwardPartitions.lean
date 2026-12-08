module

public import SingletonTransfer.Structure.JoinOrderScheme
public import SingletonTransfer.Structure.JoinResizeLimits
public import SingletonTransfer.Structure.TemplateStabilityForwardPartition

/-!
# Forward stability for arbitrary per-order comparison graphs

The comparison graphs need not be free and need not be realizations of a
fixed template.  The recovered hom-free data graph is genuinely resized to
the prescribed data order.  Its near extremality is preserved, and the
finite join comparison controls both vertex reassignment and root rounding.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Filter
open scoped Topology BigOperators
attribute [local instance] Classical.propDecidable

universe u v
variable {r q t : ℕ} {ι : Type u} {C : ι → Type v}

namespace JoinOrderScheme

def comparisons (S : KGraph.JoinOrderScheme q)
    (T : (n : ℕ) → Fin t → KGraph (r + 3) (Fin n)) (N : ℕ) (a : Fin t) :
    KGraph (r + 3) (Fin N) := S.join N (T (S.dataOrder N) a)

theorem tendsto_comparisonDistance_join
    (S : KGraph.JoinOrderScheme q)
    (T : (n : ℕ) → Fin t → KGraph (r + 3) (Fin n)) (ht : 0 < t)
    {N : ℕ → ℕ} (B : ∀ j, KGraph (r + 3) (Fin (S.dataOrder (N j))))
    {b : ℝ}
    (hD : Tendsto (fun j => S.dataOrder (N j)) atTop atTop)
    (hfrac : Tendsto (fun j => (S.dataOrder (N j) : ℝ) / N j) atTop (nhds b))
    (hB : Tendsto (fun j => comparisonDistance (T (S.dataOrder (N j))) (B j))
      atTop (nhds 0)) :
    Tendsto (fun j => comparisonDistance (comparisons S T (N j)) (S.join (N j) (B j)))
      atTop (nhds 0) := by
  have hlim := (hfrac.pow (r + 3)).mul hB
  rw [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ => comparisonDistance_nonneg _ _) ?_ hlim
  filter_upwards [hD.eventually (eventually_ge_atTop 1)] with j hj
  obtain ⟨a, ha⟩ := exists_comparisonDistance_eq (T (S.dataOrder (N j))) (B j) ht
  calc
    _ ≤ editDistance (S.join (N j) (B j)) (S.join (N j) (T (S.dataOrder (N j)) a)) :=
      comparisonDistance_le (comparisons S T (N j)) (S.join (N j) (B j)) a
    _ ≤ ((S.dataOrder (N j) : ℝ) / N j) ^ (r + 3) *
        editDistance (B j) (T (S.dataOrder (N j)) a) :=
      S.editDistance_join_le (N j) hj (B j) _
    _ = _ := congrArg (((S.dataOrder (N j) : ℝ) / N j) ^ (r + 3) * ·) ha.symm

end JoinOrderScheme

variable [∀ i, DecidableEq (C i)]

/-- The forward comparison argument for actual recovered partitions and
arbitrary comparison lists specified separately at every data order. -/
theorem approximates_partitionJoins_of_stabilityComparisons
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (T : (n : ℕ) → Fin t → KGraph (r + 3) (Fin n)) (ht : 0 < t)
    (hT : ∀ (d : ℕ → ℕ) (B : ∀ j, KGraph (r + 3) (Fin (d j))),
      NearExtremal F d B →
      Tendsto (fun j => comparisonDistance (T (d j)) (B j)) atTop (nhds 0))
    (hq : r + 3 ≤ q) {b w : ℝ} (hb : 0 < b) (hw : 0 < w)
    (S : KGraph.JoinOrderScheme q)
    (hSd : Tendsto (fun N => (S.dataOrder N : ℝ) / N) atTop (nhds b))
    (hSr : ∀ i, Tendsto (fun N => (S.rootOrder N i : ℝ) / N) atTop (nhds w))
    {N : ℕ → ℕ} (label : ∀ j, Fin (N j) → Option (Fin q))
    (B : ∀ j, KGraph (r + 3) (labelFiber (label j) none))
    (hD : Tendsto (fun j => (labelFiber (label j) none).card) atTop atTop)
    (hfree : ∀ j, HomFreeFamily F (B j))
    (hdensity : Tendsto (fun j => (B j).uniformValue) atTop (nhds (OrdinaryDensity.density F)))
    (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun j => ((labelFiber (label j) none).card : ℝ) / N j) atTop (nhds b))
    (hr : ∀ i, Tendsto (fun j => ((labelFiber (label j) (some i)).card : ℝ) / N j)
      atTop (nhds w)) :
    Tendsto (fun j => comparisonDistance (JoinOrderScheme.comparisons S T (N j))
      (partitionJoinOn (label j) (B j))) atTop (nhds 0) := by
  let d j := (labelFiber (label j) none).card
  let B' j := (B j).relabel (TemplatePartition.dataEquiv (label j))
  let m j := S.dataOrder (N j)
  let A j := resizeGraph (B' j) (m j)
  have hBfree (j : ℕ) : HomFreeFamily F (B' j) := by
    intro i h
    obtain ⟨f⟩ := h
    exact hfree j i ⟨(relabelInverseEmbedding (B j)
      (TemplatePartition.dataEquiv (label j))).toHom.comp f⟩
  have hB : NearExtremal F d B' := by
    refine ⟨hD, fun j => (hBfree j).free, ?_⟩
    simpa only [B', uniformValue_relabel_equiv] using hdensity
  have hmfrac : Tendsto (fun j => (m j : ℝ) / N j) atTop (nhds b) := hSd.comp hN
  have hm : Tendsto m atTop atTop := tendsto_nat_of_pos_ratio hb hN hmfrac
  have hratio : Tendsto (fun j => (m j : ℝ) / d j) atTop (nhds 1) :=
    tendsto_ratio_one_of_common_fraction hb hN hd hmfrac
  have hA : NearExtremal F m A :=
    nearExtremal_resizeGraph_of_homFree F hF (by omega) hB hBfree hm hratio
  have hcompare := JoinOrderScheme.tendsto_comparisonDistance_join S T ht A hm hmfrac (hT m A hA)
  have hresize : Tendsto (fun j => editDistance (partitionJoinOn (label j) (B j))
      (S.join (N j) (A j))) atTop (nhds 0) := by
    have h := tendsto_editDistance_generalJoin_resize hq hb hw
      (fun j i => labelFiber (label j) (some i))
      (fun j i => Fin (S.rootOrder (N j) i))
      (fun j => TemplatePartition.joinEquiv (label j))
      (fun j => S.vertexEquiv (N j)) B' hN hd hmfrac
      (fun i => by simpa only [Fintype.card_coe] using hr i)
      (fun i => by simpa only [Fintype.card_fin, Function.comp_def] using (hSr i).comp hN)
    simpa only [B', TemplatePartition.canonicalJoin_data_relabel,
      KGraph.JoinOrderScheme.join, A] using h
  apply squeeze_zero (fun _ => comparisonDistance_nonneg _ _)
    (fun j => comparisonDistance_triangle (JoinOrderScheme.comparisons S T (N j))
      (partitionJoinOn (label j) (B j)) (S.join (N j) (A j)) ht)
  simpa only [zero_add] using hresize.add hcompare

end SingletonTransfer.Structure
