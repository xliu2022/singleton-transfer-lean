module

public import SingletonTransfer.Structure.TemplateStability
public import SingletonTransfer.Structure.TemplateJoinLimits
public import SingletonTransfer.Structure.OptimalMasses
public import SingletonTransfer.Structure.JoinLifting
public import SingletonTransfer.Structure.JoinEditLimits

/-!
# The reverse direction for the prescribed fixed templates

Actual near-extremal data graphs are cleaned and lifted. The exact joined
template realization and inverse edit estimate return approximation by the
original prescribed data templates. The comparison templates need not be free.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 800000
namespace SingletonTransfer.Structure

open KGraph Filter
open scoped Topology BigOperators

universe u v
variable {k q t : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem stableRelativeTo_data_of_join
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density F))
    (T : Fin t → FiniteWeightedTemplate k)
    (hstable : StableRelativeTo (fun _ : Unit => forbiddenGraph F hF hk q hq)
      (fun i => (T i).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one)) :
    StableRelativeTo F T := by
  have hqk := (proposition_2_3.{u, v, 0} F hF hk q hq).1
  obtain ⟨K, _, n₀, hbound⟩ := exists_uniform_roundedJoin_reverse_bound hk hqk
    M.root_pos M.data_pos M.sum_one
  refine ⟨hstable.1, ?_⟩
  intro n G hG
  let B (j : ℕ) := homFreeCore F hF (G j)
  let N (j : ℕ) := roundedJoinOrder q M.rootMass M.dataMass (n j)
  let L (j : ℕ) := roundedJoin q M.rootMass M.dataMass (B j)
  let U (j : ℕ) (i : Fin t) := roundedJoin q M.rootMass M.dataMass ((T i).realization (n j))
  let J (j : ℕ) (i : Fin t) :=
    ((T i).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one).realization (N j)
  have hL : NearExtremal (fun _ : Unit => forbiddenGraph F hF hk q hq) N L :=
    hG.roundedJoin_homFreeCore hF hk hq M.root_pos.le M.data_pos M.sum_one M.maximizes
  have happrox : Tendsto (fun j => comparisonDistance (J j) (L j)) atTop (nhds 0) :=
    hstable.2 N L hL
  have hround (i : Fin t) : Tendsto (fun j => editDistance (J j i) (U j i)) atTop (nhds 0) := by
    simpa only [J, U, N, editDistance_comm] using
      (T i).tendsto_editDistance_roundedJoin_realization (by omega) q
        M.root_pos M.data_pos M.sum_one hG.1
  have herr : Tendsto (fun j => ∑ i, editDistance (J j i) (U j i)) atTop (nhds 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hround i)
  have hU : Tendsto (fun j => comparisonDistance (U j) (L j)) atTop (nhds 0) := by
    apply squeeze_zero (fun j => comparisonDistance_nonneg (U j) (L j))
      (fun j => comparisonDistance_change_comparisons_le (J j) (U j) (L j) hstable.1)
    simpa only [add_zero] using happrox.add herr
  have hdata : Tendsto (fun j => comparisonDistance (fun i => (T i).realization (n j)) (B j))
      atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall fun j =>
      comparisonDistance_nonneg (fun i => (T i).realization (n j)) (B j)) ?_
      (by simpa only [mul_zero] using hU.const_mul K)
    filter_upwards [hG.1.eventually (eventually_ge_atTop n₀)] with j hj
    obtain ⟨i, hi⟩ := exists_comparisonDistance_eq (U j) (L j) hstable.1
    calc
      _ ≤ editDistance (B j) ((T i).realization (n j)) :=
        comparisonDistance_le (fun i => (T i).realization (n j)) (B j) i
      _ ≤ K * editDistance (L j) (U j i) := hbound (n j) hj (B j) ((T i).realization (n j))
      _ = K * comparisonDistance (U j) (L j) := congrArg (fun x => K * x) hi.symm
  have hclean : Tendsto (fun j => editDistance (G j) (B j)) atTop (nhds 0) :=
    tendsto_editDistance_homFreeCore F hk hF n G hG.1 hG.2.1
  apply squeeze_zero (fun j => comparisonDistance_nonneg (fun i => (T i).realization (n j)) (G j))
    (fun j => comparisonDistance_triangle (fun i => (T i).realization (n j)) (G j) (B j) hstable.1)
  simpa only [add_zero] using hclean.add hdata

/-- The same conclusion for the actual optimizing masses selected by the construction. -/
theorem stableRelativeTo_data_of_forbiddenGraph
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q) (T : Fin t → FiniteWeightedTemplate k)
    (hstable : let M := optimalJoinMasses F hF hk q hq
      StableRelativeTo (fun _ : Unit => forbiddenGraph F hF hk q hq)
        (fun i => (T i).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one)) :
    StableRelativeTo F T :=
  stableRelativeTo_data_of_join F hF hk q hq (optimalJoinMasses F hF hk q hq) T hstable

end SingletonTransfer.Structure
