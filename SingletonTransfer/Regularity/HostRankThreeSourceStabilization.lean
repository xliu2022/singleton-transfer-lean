module

public import SingletonTransfer.Regularity.PairHostSourceStabilization
public import SingletonTransfer.Regularity.PairHostInitialGeometry
public import SingletonTransfer.Regularity.HostRankThreeSourceSuccess

/-!
# Actual fixed-parameter triple-source stabilization from arbitrary inputs

The initial pair geometry is constructed from the actual unary labels and
a constant pair source. Its class order is chosen to satisfy the complete
backward cutoff schedule. The proved geometric iteration then produces a
successful source on an actual regular equitable balanced pair hierarchy.
All numerical bounds precede the actual old vertex classes, unary labels
and original triple source. No initial regular geometry, step constructor,
small energy gap or successful source is supplied as a hypothesis.

The output error and test parameters are fixed at the start. This module
does not assert the complete final-alphabet-vector schedule or construct
a balanced rank-three hierarchy.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement WeightedKernel FacePartition Reduced.Sampling

universe u

attribute [local instance] Classical.propDecidable

/-- Starting from arbitrary equal old classes and unary labels, construct
an actual successful triple-source geometry with prescribed total discard
budget and final class-order divisibility. The final bound precedes all
actual hosts and original triple sources. -/
theorem exists_host_rankThree_source_stabilization
    (c q : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hq : 0 < q)
    (η : ℕ → ℕ → ℝ) (hη : ∀ M t, 0 < η M t)
    {γ ν ρ : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ m₀ : ℕ, 3 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ U : ℕ, 0 < U ∧ ∀ d : ℕ, 0 < d → ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n → ∀ (V : Fin m → Type u) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P₀ : Labeling V 1 a) (H : Finset (Sigma V) → Fin c),
            ∃ S : PairHostGeometry.{u, u} (Sigma V),
              m ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
              S.Good q (η S.alphabet (Fintype.card S.Index)) (1 / 2) ∧
              S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) ∧
              S.DiscardBudget ρ ∧ d ∣ S.order ∧ S.SourceSuccess H q γ ν := by
  classical
  obtain ⟨L, m₀, ξ, ε, _hL, hm₀, hξ, hε, hεone, hsum, hcap, hbudget⟩ :=
    exists_rankThree_iteration_budget_for_discard c hν hρ
  let α : ℝ := min (1 / 4) (ρ / 2)
  have hαpos : 0 < α := lt_min (by norm_num) (div_pos hρ (by norm_num))
  have hαquarter : α ≤ 1 / 4 := min_le_left _ _
  have hαone : α < 1 := hαquarter.trans_lt (by norm_num)
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm
  have hm3 : 3 ≤ m := hm₀.trans hm
  have hmpos : 0 < m := lt_of_lt_of_le (by decide : 0 < 3) hm3
  obtain ⟨Minit, Uinit, _hMinit, _hUinit, hinitial⟩ :=
    exists_initial_geometry_before_divisibility.{u} m a hmpos ⟨hαpos, hαone⟩ q hq η hη
  let t := max Uinit (max Minit 1)
  obtain ⟨U, hU, hcore⟩ := exists_source_stabilization_from_geometry.{u, u, 0}
    c q m L t hc hq hm3 η hη hγ hν hξ ⟨hε, hεone⟩ hαquarter hsum
    (fun s hs => hbudget s (hm.trans hs)) hcap
  refine ⟨U, hU, ?_⟩
  intro d hd
  obtain ⟨Ncore, _hNcore, hrun⟩ := hcore d hd
  let D := d * max 1 Ncore
  have hD : 0 < D := Nat.mul_pos hd
    (lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _))
  obtain ⟨N, hN, hstart⟩ := hinitial D hD
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize P₀ H
  obtain ⟨S₀, hS₀alphabet, hS₀div, hS₀index, _hS₀count, hS₀complex,
      _hS₀outside, hS₀good, hS₀discard, hS₀root⟩ := hstart n hn V hsize P₀
  have hS₀divd : d ∣ S₀.order := (dvd_mul_right d (max 1 Ncore)).trans hS₀div
  have hS₀order : Ncore ≤ S₀.order := by
    apply le_trans ?_ (Nat.le_of_dvd S₀.order_pos hS₀div)
    calc
      Ncore ≤ max 1 Ncore := Nat.le_max_right _ _
      _ = 1 * max 1 Ncore := (one_mul _).symm
      _ ≤ d * max 1 Ncore := Nat.mul_le_mul_right _ hd
  have hgood : S₀.Good q (η S₀.alphabet (Fintype.card S₀.Index)) (1 / 2) := by
    simpa only [hS₀alphabet] using hS₀good
  obtain ⟨i, hi, S, _hreach, hInv, hsuccess, hcomplex⟩ :=
    hrun (Sigma V) (Fin (a 1)) (fun x : Sigma V => P₀.unaryColour x.1 x.2)
      H S₀ hgood hS₀index hS₀root hS₀discard hS₀divd hS₀complex hS₀order
  exact ⟨S, hInv.2.1, hcomplex, hInv.1, hInv.2.2.1,
    hInv.discard_total hε.le (min_le_right _ _) hsum (Nat.le_of_lt hi),
    hInv.2.2.2.2, hsuccess⟩

/-- The same final actual geometry carries one full original-host source,
regular on all its nonempty triple boundaries at the new actual densities.
All source edits have total fixed-original-host mass at most nu, and the
original source is retained outside the represented crossing triples. -/
theorem exists_host_rankThree_source_approximation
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
              (∑ E ∈ changedLabels H H', hostEdgeWeight 3 E) ≤ ν := by
  classical
  obtain ⟨m₀, hm₀, hclasses⟩ :=
    exists_host_rankThree_source_stabilization.{u} c q a hc hq η hη hγ hν hρ
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm
  obtain ⟨U, hU, hdivisor⟩ := hclasses m hm
  refine ⟨U, hU, ?_⟩
  intro d hd
  obtain ⟨N, hN, hhost⟩ := hdivisor d hd
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize P₀ H
  obtain ⟨S, hindex, hcomplex, hgood, hroot, hdiscard, hdiv, hsuccess⟩ :=
    hhost n hn V hsize P₀ H
  obtain ⟨H', houtside, hregular, hedit⟩ := RankThreeSourceSuccess.exists_host_source
    S.hierarchy H S.embedding S.class_card hν.le hsuccess
  exact ⟨S, H', hindex, hcomplex, hgood, hroot, hdiscard, hdiv,
    houtside, hregular, hedit⟩

end SingletonTransfer.Regularity.PairHostGeometry
