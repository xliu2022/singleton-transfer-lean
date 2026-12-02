module

public import SingletonTransfer.Regularity.HostRankSourceStabilization
public import SingletonTransfer.Regularity.RankBalancedCompletionSchedule
public import SingletonTransfer.Regularity.RankHostSuccessorGeometry
public import SingletonTransfer.Regularity.ColourPackingBounds

/-!
# One complete induction step for the actual host hierarchy

The new alphabet is selected from the requested source edit budget.
All later tests, errors and balance requests are evaluated on the full
final alphabet. The actual lower-rank source iteration supplies the
prefix; the terminal extension adds one rank on those same vertices.
Every conclusion belongs to that single returned hierarchy and source.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open ComplexPartition RankHostGeometry VertexRefinement

universe u

attribute [local instance] Classical.propDecidable

/-- An actual construction at rank r+1 yields an actual construction at
rank r+2, with all full-vector requests and original-host budgets. -/
theorem hostHierarchyConstruction_succ {r : ℕ}
    (ih : HostHierarchyConstruction.{u} r) : HostHierarchyConstruction.{u} (r + 1) := by
  intro c m t₀ a hc hm ν ρ hν hρ q hq δ hδ σ hσ
  obtain ⟨M, hM, _hmin, _hdiv, hpacking, _⟩ :=
    exists_colourPacking_parameters_divisible c 0 1 (by decide)
      (show 0 < ν / 2 by positivity)
  have hratio : (2 * c / M : ℝ) ≤ ν / 2 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hM)).mpr
    simpa only [mul_comm (ν / 2)] using hpacking
  let q' : (ℕ → ℕ) → ℕ → ℕ := fun b t => q (successorRankAlphabet r b M) t
  let δ' : (ℕ → ℕ) → ℕ → ℕ → ℝ := fun b t => δ (successorRankAlphabet r b M) t
  let σ' : (ℕ → ℕ) → ℕ → ℝ := fun b t => σ (successorRankAlphabet r b M) t
  have hq' (b : ℕ → ℕ) (t : ℕ) : 0 < q' b t := hq _ _
  have hδ' (b : ℕ → ℕ) (t j : ℕ) : 0 < δ' b t j := hδ _ _ _
  have hσ' (b : ℕ → ℕ) (t : ℕ) : 0 < σ' b t ∧ σ' b t < 1 := hσ _ _
  obtain ⟨ε, hε, δsrc, hδsrc, Ksplit, _hKsplit, hcomplete⟩ :=
    exists_balanced_rank_completion_schedules.{u, u} r c M hc hM
      q' hq' δ' hδ' σ' hσ'
  obtain ⟨U, hU, hbound⟩ := exists_host_rank_source_stabilization_of_construction.{u}
    ih c m t₀ a hc hm q' hq' ε (fun b t j => (hε b t j).1)
      δsrc hδsrc (show 0 < ν / 2 by positivity) hρ
  refine ⟨max U M, hU.trans_le (Nat.le_max_left _ _), ?_⟩
  intro K d hd
  obtain ⟨N, hN, hhost⟩ := hbound
    (fun b t => max (Ksplit b t) (K (successorRankAlphabet r b M) t)) d hd
  refine ⟨N, hN, ?_⟩
  intro n hn I instI instOrder hI V instV hsize P₀ H
  obtain ⟨S, τ, ι, hmap, hinj, hindex, hcomplex, hgood, hroot, hdiscard,
    hdiv, horder, hsource⟩ := hhost n hn I hI V hsize P₀ H
  have hcompletion := hcomplete (Sigma V) S ((Nat.le_max_left _ _).trans horder)
    hgood H (show 0 ≤ ν / 2 by positivity) hsource
  obtain ⟨R, _htrunc, hRgood, hRsource⟩ :=
    hcompletion.exists_successor_hierarchy hM (hσ' _ _).2
  refine ⟨S.successorGeometry M hM R, τ, ι, hmap, hinj, hindex, ?_, hRgood,
    hroot, hdiscard, hdiv, (Nat.le_max_right _ _).trans horder, ?_⟩
  · exact (S.complexity_successorGeometry_le M hM R).trans (max_le_max hcomplex le_rfl)
  · exact hRsource.mono (by linarith only [hratio])

end SingletonTransfer.Regularity
