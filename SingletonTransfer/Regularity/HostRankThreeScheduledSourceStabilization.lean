module

public import SingletonTransfer.Regularity.ScheduledPairHostSourceStabilization
public import SingletonTransfer.Regularity.ScheduledPairHostInitialGeometry
public import SingletonTransfer.Regularity.HostRankThreeSourceSuccess

/-!
# Actual triple-source stabilization with scheduled final requests

Tests and both regularity errors depend on the actual final pair alphabet
and class count. The complexity bound precedes even the requested final
class-order cutoff function, as well as divisibility and all actual data.
A low branch meets that cutoff at early stopping. The fixed original-host
energy gain remains independent of these scheduled requests.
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
theorem exists_host_rankThree_scheduled_source_stabilization
    (c : ℕ) (a : ℕ → ℕ) (hc : 0 < c)
    (q : ℕ → ℕ → ℕ) (hq : ∀ M t, 0 < q M t)
    (η : ℕ → ℕ → ℝ) (hη : ∀ M t, 0 < η M t)
    (γ : ℕ → ℕ → ℝ) (hγ : ∀ M t, 0 < γ M t)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ m₀ : ℕ, 3 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ U : ℕ, 0 < U ∧ ∀ K : ℕ → ℕ → ℕ, ∀ d : ℕ, 0 < d → ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n → ∀ (V : Fin m → Type u) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P₀ : Labeling V 1 a) (H : Finset (Sigma V) → Fin c),
            ∃ S : PairHostGeometry.{u, u} (Sigma V),
              m ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
              S.Good (q S.alphabet (Fintype.card S.Index)) (η S.alphabet (Fintype.card S.Index)) (1 / 2) ∧
              S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) ∧
              S.DiscardBudget ρ ∧ d ∣ S.order ∧
              K S.alphabet (Fintype.card S.Index) ≤ S.order ∧
              S.SourceSuccess H (q S.alphabet (Fintype.card S.Index))
                (γ S.alphabet (Fintype.card S.Index)) ν := by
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
    exists_scheduled_initial_geometry_before_divisibility.{u} m a hmpos ⟨hαpos, hαone⟩ q hq η hη
  let t := max Uinit (max Minit 1)
  obtain ⟨U, hU, hcore⟩ := exists_scheduled_source_stabilization_from_geometry.{u, u, 0}
    c m L t hc hm3 q hq η hη γ hγ hν hξ ⟨hε, hεone⟩ hαquarter hsum
    (fun s hs => hbudget s (hm.trans hs)) hcap
  refine ⟨U, hU, ?_⟩
  intro K d hd
  obtain ⟨Ncore, _hNcore, hrun⟩ := hcore K d hd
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
  have hgood : S₀.Good (q S₀.alphabet (Fintype.card S₀.Index)) (η S₀.alphabet (Fintype.card S₀.Index)) (1 / 2) := by
    simpa only [hS₀alphabet] using hS₀good
  obtain ⟨i, hi, S, _hreach, hInv, hsuccess, horder, hcomplex⟩ :=
    hrun (Sigma V) (Fin (a 1)) (fun x : Sigma V => P₀.unaryColour x.1 x.2)
      H S₀ hgood hS₀index hS₀root hS₀discard hS₀divd hS₀complex hS₀order
  exact ⟨S, hInv.2.1, hcomplex, hInv.1, hInv.2.2.1,
    hInv.discard_total hε.le (min_le_right _ _) hsum (Nat.le_of_lt hi),
    hInv.2.2.2.2, horder, hsuccess⟩

/-- The same final actual geometry carries one full original-host source,
regular on all its nonempty triple boundaries at the new actual densities.
All source edits have total fixed-original-host mass at most nu, and the
original source is retained outside the represented crossing triples. -/
theorem exists_host_rankThree_scheduled_source_approximation
    (c : ℕ) (a : ℕ → ℕ) (hc : 0 < c)
    (q : ℕ → ℕ → ℕ) (hq : ∀ M t, 0 < q M t)
    (η : ℕ → ℕ → ℝ) (hη : ∀ M t, 0 < η M t)
    (γ : ℕ → ℕ → ℝ) (hγ : ∀ M t, 0 < γ M t)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ m₀ : ℕ, 3 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ U : ℕ, 0 < U ∧ ∀ K : ℕ → ℕ → ℕ, ∀ d : ℕ, 0 < d → ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n → ∀ (V : Fin m → Type u) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P₀ : Labeling V 1 a) (H : Finset (Sigma V) → Fin c),
            ∃ (S : PairHostGeometry.{u, u} (Sigma V)) (H' : Finset (Sigma V) → Fin c),
              m ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
              S.Good (q S.alphabet (Fintype.card S.Index)) (η S.alphabet (Fintype.card S.Index)) (1 / 2) ∧
              S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) ∧
              S.DiscardBudget ρ ∧ d ∣ S.order ∧
              K S.alphabet (Fintype.card S.Index) ≤ S.order ∧
              (∀ E, (¬ ∃ x : Σ e : Face 3 S.Index, LocalVertices S.Vertex e.val,
                embeddedAssignmentEdge S.embedding x = E) → H' E = H E) ∧
              (∀ (e : Face 3 S.Index) p, (relation S.hierarchy p e.val).Nonempty → ∀ j,
                RegularOn ((relation S.hierarchy p e.val).filter
                  (fun x => H' ((LocalVertices.toEdge x).image S.embedding) = j))
                  (relation S.hierarchy p e.val) (FaceTest (q S.alphabet (Fintype.card S.Index)) e)
                  (relativeDensity ((relation S.hierarchy p e.val).filter
                    (fun x => H' ((LocalVertices.toEdge x).image S.embedding) = j))
                    (relation S.hierarchy p e.val)) (γ S.alphabet (Fintype.card S.Index))) ∧
              (∑ E ∈ changedLabels H H', hostEdgeWeight 3 E) ≤ ν := by
  classical
  obtain ⟨m₀, hm₀, hclasses⟩ :=
    exists_host_rankThree_scheduled_source_stabilization.{u} c a hc q hq η hη γ hγ hν hρ
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm
  obtain ⟨U, hU, hdivisor⟩ := hclasses m hm
  refine ⟨U, hU, ?_⟩
  intro K d hd
  obtain ⟨N, hN, hhost⟩ := hdivisor K d hd
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize P₀ H
  obtain ⟨S, hindex, hcomplex, hgood, hroot, hdiscard, hdiv, horder, hsuccess⟩ :=
    hhost n hn V hsize P₀ H
  obtain ⟨H', houtside, hregular, hedit⟩ := RankThreeSourceSuccess.exists_host_source
    S.hierarchy H S.embedding S.class_card hν.le hsuccess
  exact ⟨S, H', hindex, hcomplex, hgood, hroot, hdiscard, hdiv, horder,
    houtside, hregular, hedit⟩

end SingletonTransfer.Regularity.PairHostGeometry
