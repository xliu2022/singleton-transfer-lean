module

public import SingletonTransfer.Regularity.HostRankThreeScheduledSourceStabilization
public import SingletonTransfer.Regularity.RankThreeBalancedCompletionSchedule
public import SingletonTransfer.Regularity.HostRankThreeRegularApproximation

/-!
# An actual full rank-three host hierarchy

The arbitrary-data source iteration supplies the same retained pair
geometry needed by the terminal triple splitter. Smaller internal errors
pay the requested final profile balance. The triple alphabet can be
selected before all final error and test schedules. All hierarchy and
decoded-source conclusions concern the same actual objects.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement WeightedKernel FacePartition Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

/-- A complete compatible rank-three hierarchy from arbitrary unary
labels and an arbitrary original source. The final alphabet, both actual
rank errors, tests and profile balance are simultaneous; the complexity
bound precedes even a later requested terminal class-order function. -/
theorem exists_host_rankThree_hierarchy_bound
    (c M₃ : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hM₃ : 0 < M₃)
    (q : ℕ → ℕ → ℕ) (hq : ∀ M t, 0 < q M t)
    (η γ σ : ℕ → ℕ → ℝ) (hη : ∀ M t, 0 < η M t)
    (hγ : ∀ M t, 0 < γ M t) (hσ : ∀ M t, 0 < σ M t ∧ σ M t < 1)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ m₀ : ℕ, 3 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ U : ℕ, 0 < U ∧ M₃ ≤ U ∧
        ∀ K : ℕ → ℕ → ℕ, ∀ d : ℕ, 0 < d → ∃ N : ℕ, 0 < N ∧
          ∀ n : ℕ, N ≤ n → ∀ (V : Fin m → Type u) [∀ i, Fintype (V i)],
            (∀ i, Fintype.card (V i) = n) →
            ∀ (P₀ : Labeling V 1 a) (H : Finset (Sigma V) → Fin c),
              ∃ S : PairHostGeometry.{u, u} (Sigma V),
                m ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
                S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) ∧
                S.DiscardBudget ρ ∧ d ∣ S.order ∧
                K S.alphabet (Fintype.card S.Index) ≤ S.order ∧
                S.RankThreeApproximation H M₃ (q S.alphabet (Fintype.card S.Index))
                  (η S.alphabet (Fintype.card S.Index))
                  (γ S.alphabet (Fintype.card S.Index))
                  (σ S.alphabet (Fintype.card S.Index)) (ν + 2 * c / M₃) := by
  classical
  obtain ⟨ε, hε, δsrc, hδsrc, Ksplit, _hKsplit, hcomplete⟩ :=
    exists_balanced_rankThree_completion_schedules.{u, u}
      c M₃ hc hM₃ q hq η γ σ hη hγ hσ
  obtain ⟨m₀, hm₀, hclasses⟩ := exists_host_rankThree_scheduled_source_stabilization.{u}
    c a hc q hq ε (fun M t => (hε M t).1) δsrc hδsrc hν hρ
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm
  obtain ⟨U, hU, hbound⟩ := hclasses m hm
  refine ⟨max U M₃, hU.trans_le (Nat.le_max_left _ _), Nat.le_max_right _ _, ?_⟩
  intro K d hd
  obtain ⟨N, hN, hhost⟩ := hbound (fun M t => max (Ksplit M t) (K M t)) d hd
  refine ⟨N, hN, ?_⟩
  intro n hn V instHierarchyVertex hsize P₀ H
  obtain ⟨S, hindex, hcomplex, hgood, hroot, hdiscard, hdiv, horder, hsuccess⟩ :=
    hhost n hn V hsize P₀ H
  exact ⟨S, hindex, hcomplex.trans (Nat.le_max_left _ _), hroot, hdiscard, hdiv,
    (Nat.le_max_right _ _).trans horder,
    hcomplete (Sigma V) S ((Nat.le_max_left _ _).trans horder) hgood H hν.le hsuccess⟩

/-- Choose the final triple alphabet from the original colour count and
edit budget before any final error, test or balance schedules. Its lower
bound and divisibility can also be prescribed. The final true total-host
source edit mass is at most nu. -/
theorem exists_host_rankThree_hierarchy_before_errors
    (c M₀ D₀ : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hD₀ : 0 < D₀)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ M₃ : ℕ, 0 < M₃ ∧ M₀ ≤ M₃ ∧ D₀ ∣ M₃ ∧
      ∀ (q : ℕ → ℕ → ℕ), (∀ M t, 0 < q M t) →
        ∀ (η γ σ : ℕ → ℕ → ℝ), (∀ M t, 0 < η M t) →
          (∀ M t, 0 < γ M t) → (∀ M t, 0 < σ M t ∧ σ M t < 1) →
          ∃ m₀ : ℕ, 3 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
            ∃ U : ℕ, 0 < U ∧ M₃ ≤ U ∧
              ∀ K : ℕ → ℕ → ℕ, ∀ d : ℕ, 0 < d → ∃ N : ℕ, 0 < N ∧
                ∀ n : ℕ, N ≤ n → ∀ (V : Fin m → Type u) [∀ i, Fintype (V i)],
                  (∀ i, Fintype.card (V i) = n) →
                  ∀ (P₀ : Labeling V 1 a) (H : Finset (Sigma V) → Fin c),
                    ∃ S : PairHostGeometry.{u, u} (Sigma V),
                      m ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
                      S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) ∧
                      S.DiscardBudget ρ ∧ d ∣ S.order ∧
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
  obtain ⟨m₀, hm₀, hclasses⟩ := exists_host_rankThree_hierarchy_bound.{u}
    c M₃ a hc hM₃ q hq η γ σ hη hγ hσ (show 0 < ν / 2 by positivity) hρ
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm
  obtain ⟨U, hU, hM₃U, hbound⟩ := hclasses m hm
  refine ⟨U, hU, hM₃U, ?_⟩
  intro K d hd
  obtain ⟨N, hN, hhost⟩ := hbound K d hd
  refine ⟨N, hN, ?_⟩
  intro n hn V instBeforeErrorsVertex hsize P₀ H
  obtain ⟨S, hindex, hcomplex, hroot, hdiscard, hdiv, horder, hcompletion⟩ :=
    hhost n hn V hsize P₀ H
  exact ⟨S, hindex, hcomplex, hroot, hdiscard, hdiv, horder,
    hcompletion.mono le_rfl le_rfl le_rfl (by linarith only [hratio])⟩

/-- The actual decoded source of a full rank-three hierarchy pays the
same omitted-or-edited event as the source-only construction. -/
theorem RankThreeApproximation.exists_source_with_coverage
    {Host : Type v} [Fintype Host] [DecidableEq Host]
    {S : PairHostGeometry.{u, v} Host} {c M₃ q : ℕ} {H : Finset Host → Fin c}
    {η γ σ ν ρ : ℝ} (h : S.RankThreeApproximation H M₃ q η γ σ ν)
    (hdiscard : S.DiscardBudget ρ) :
    ∃ (R : Labeling S.Vertex 3 (rankThreeAlphabet S.alphabet M₃))
      (decode : ∀ e : Face 3 S.Index,
        Profile e.val 2 (rankThreeAlphabet S.alphabet M₃) →
          Fin ((rankThreeAlphabet S.alphabet M₃) 3) → Fin c)
      (H' : Finset Host → Fin c),
      R.truncate (by decide : 2 ≤ 3) = S.hierarchy.prepareRankThree M₃ ∧
      RegularCells R (fun _ => q) (rankThreeError η γ) ∧
      EquitableCells R ∧ ApproxEquitableCells R (rankThreeError η γ) ∧
      BalancedProfiles R σ ∧
      (∀ p : Profile S.Index 3 (rankThreeAlphabet S.alphabet M₃), (fiber R p).Nonempty) ∧
      (∀ (e : Face 3 S.Index) (x : LocalVertices S.Vertex e.val),
        H' ((LocalVertices.toEdge x).image S.embedding) =
          decode e (ofAssignment ((S.hierarchy.prepareRankThree M₃).restrict e.val) x)
            (R.topLabel e x)) ∧
      (∀ E, (¬ ∃ x : Σ e : Face 3 S.Index, LocalVertices S.Vertex e.val,
        embeddedAssignmentEdge S.embedding x = E) → H' E = H E) ∧
      mass (hostEdgeWeight 3) (changedLabels H H') ≤ ν ∧
      mass (hostEdgeWeight 3) (S.approximationError H H') ≤
        ν + 3 * ρ + 3 / (Fintype.card S.Index : ℝ) := by
  obtain ⟨R, decode, H', htrunc, hreg, heq, happ, hbalance, hfull, hdecode, hout, hedit⟩ := h
  exact ⟨R, decode, H', htrunc, hreg, heq, happ, hbalance, hfull, hdecode, hout, hedit,
    S.mass_approximationError_le H H' hdiscard hedit⟩

end SingletonTransfer.Regularity.PairHostGeometry
