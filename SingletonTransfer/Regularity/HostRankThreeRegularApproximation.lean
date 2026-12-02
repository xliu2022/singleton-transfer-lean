module

public import SingletonTransfer.Regularity.HostRankThreeSourceStabilization
public import SingletonTransfer.Regularity.PairHostCrossingCoverage
public import SingletonTransfer.Weighted.SetSections

/-!
# Actual original-host rank-three regular approximation

The approximation error is the union of the actual omitted crossing
domain and the actual source-label changes. Its mass is measured with
the original host denominator. The existing source approximation supplies
the same geometry and source together with the combined error bound;
all numerical choices retain their original quantifier order.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement WeightedKernel FacePartition Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

section ActualError

variable {Host : Type v} [Fintype Host] [DecidableEq Host] {C : Type w}

/-- The actual original-host sets omitted from the retained crossing
domain or assigned a different source label. -/
def approximationError (S : PairHostGeometry.{u, v} Host)
    (H H' : Finset Host → C) : Finset (Finset Host) :=
  S.omittedCrossing 3 ∪ changedLabels H H'

/-- Actual discard and source-edit budgets pay for the full approximation
error, with the same original-host measure for both contributions. -/
theorem mass_approximationError_le (S : PairHostGeometry.{u, v} Host)
    (H H' : Finset Host → C) {ν ρ : ℝ} (hdiscard : S.DiscardBudget ρ)
    (hedit : mass (hostEdgeWeight 3) (changedLabels H H') ≤ ν) :
    mass (hostEdgeWeight 3) (S.approximationError H H') ≤
      ν + 3 * ρ + 3 / (Fintype.card S.Index : ℝ) := by
  calc
    _ ≤ mass (hostEdgeWeight 3) (S.omittedCrossing 3) +
        mass (hostEdgeWeight 3) (changedLabels H H') :=
      mass_union_le (hostEdgeWeight_nonneg 3) _ _
    _ ≤ (3 * ρ + 3 / (Fintype.card S.Index : ℝ)) + ν :=
      add_le_add (S.mass_omittedCrossing_three_le hdiscard) hedit
    _ = _ := by ring

end ActualError

/-- The actual full-host source is regular on every nonempty triple
boundary of the final pair hierarchy. The omitted-domain and combined
approximation errors have uniform bounds in terms of the initial class
count, with all numerical bounds chosen before the actual input data. -/
theorem exists_host_rankThree_regular_approximation
    (c q : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hq : 0 < q)
    (η : ℕ → ℕ → ℝ) (hη : ∀ M t, 0 < η M t)
    {γ ν ρ : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ m₀ : ℕ, 3 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ U : ℕ, 0 < U ∧ ∀ d : ℕ, 0 < d → ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n → ∀ (V : Fin m → Type u) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P₀ : Labeling V 1 a) (H : Finset (Sigma V) → Fin c),
            ∃ (S : PairHostGeometry.{u, u} (Sigma V)) (H' : Finset (Sigma V) → Fin c),
              m ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
              S.Good q (η S.alphabet (Fintype.card S.Index)) (1 / 2) ∧
              S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) ∧
              S.DiscardBudget ρ ∧ d ∣ S.order ∧
              (∀ E, (¬ ∃ x : Σ e : Face 3 S.Index, LocalVertices S.Vertex e.val,
                embeddedAssignmentEdge S.embedding x = E) → H' E = H E) ∧
              (∀ (e : Face 3 S.Index) p, (relation S.hierarchy p e.val).Nonempty → ∀ j,
                RegularOn ((relation S.hierarchy p e.val).filter
                  (fun x => H' ((LocalVertices.toEdge x).image S.embedding) = j))
                  (relation S.hierarchy p e.val) (FaceTest q e)
                  (relativeDensity ((relation S.hierarchy p e.val).filter
                    (fun x => H' ((LocalVertices.toEdge x).image S.embedding) = j))
                    (relation S.hierarchy p e.val)) γ) ∧
              (∑ E ∈ changedLabels H H', hostEdgeWeight 3 E) ≤ ν ∧
              mass (hostEdgeWeight 3) (S.omittedCrossing 3) ≤
                3 * ρ + 3 / (m : ℝ) ∧
              mass (hostEdgeWeight 3) (S.approximationError H H') ≤
                ν + 3 * ρ + 3 / (m : ℝ) := by
  classical
  obtain ⟨m₀, hm₀, hclasses⟩ :=
    exists_host_rankThree_source_approximation.{u} c q a hc hq η hη hγ hν hρ
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm
  obtain ⟨U, hU, hdivisor⟩ := hclasses m hm
  refine ⟨U, hU, ?_⟩
  intro d hd
  obtain ⟨N, hN, hhost⟩ := hdivisor d hd
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize P₀ H
  obtain ⟨S, H', hindex, hcomplex, hgood, hroot, hdiscard, hdiv,
      houtside, hregular, hedit⟩ := hhost n hn V hsize P₀ H
  have hmpos : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) (hm₀.trans hm))
  have hindexR : (m : ℝ) ≤ Fintype.card S.Index := by exact_mod_cast hindex
  have hreciprocal : 3 / (Fintype.card S.Index : ℝ) ≤ 3 / (m : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hmpos hindexR
  refine ⟨S, H', hindex, hcomplex, hgood, hroot, hdiscard, hdiv,
    houtside, hregular, hedit, ?_, ?_⟩
  · exact (S.mass_omittedCrossing_three_le hdiscard).trans
      (add_le_add le_rfl hreciprocal)
  · exact (S.mass_approximationError_le H H' hdiscard hedit).trans
      (add_le_add le_rfl hreciprocal)

end SingletonTransfer.Regularity.PairHostGeometry
