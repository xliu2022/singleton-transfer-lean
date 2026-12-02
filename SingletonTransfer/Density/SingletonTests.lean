module

public import SingletonTransfer.Density.SingletonTestsFinite
public import SingletonTransfer.Density.TestTransport
public import SingletonTransfer.Density.OrdinaryUpper
public import SingletonTransfer.Palette.SymmetricCoordinateDegree
public import SingletonTransfer.Palette.CoordinateDegreeRationalApproximation

/-! The one-singleton coordinate system has exactly the ordinary Turán
density. Optimal symmetric weights give genuine minimum degree in every
coordinate; rational full clones realize it at arbitrarily large orders. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.TestDensity

open scoped BigOperators
open KGraph Palette TestSystem

universe u v w
variable {k : ℕ} {ι : Type u} {C : ι → Type v}
  {V : Type w} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

theorem realizable_singleton_of_lt_lagrangian [Nonempty V]
    {F : ∀ i, KGraph (k + 1) (C i)} (G : KGraph (k + 1) V)
    (hG : HomFreeFamily F G) (s : Fin (k + 1)) {a : ℝ}
    (ha : a < lagrangian G.toPalette) :
    realizable F (singletonCoordinate s) a := by
  classical
  obtain ⟨w, hw, hopt⟩ := exists_weightedValue_eq_lagrangian G.toPalette
  have hdeg := G.toPalette_symmetric.coordinateDegreeAtLeast_lagrangian
    (by omega) hw hopt
  obtain ⟨n, hn, _, hnDegree⟩ := exists_counts_coordinateDegree_approx
    G.toPalette hw hdeg (sub_pos.mpr ha)
  have hnd : G.toPalette.CoordinateDegreeAtLeast
      (fun x => (n x : ℝ) / (∑ y, n y : ℕ)) a := by
    simpa only [sub_sub_cancel] using hnDegree
  intro η hη N
  let m : V → ℕ := fun x => (N + 1) * n x
  have hsum : (∑ x, m x) = (N + 1) * ∑ x, n x := by
    simp only [m, Finset.mul_sum]
  have hm : 0 < ∑ x, m x := by rw [hsum]; exact Nat.mul_pos (Nat.succ_pos N) hn
  have hNm : N ≤ ∑ x, m x := by rw [hsum]; nlinarith
  have hweight : (fun x => (m x : ℝ) / (∑ y, m y : ℕ)) =
      fun x => (n x : ℝ) / (∑ y, n y : ℕ) := by
    funext x
    change (((N + 1) * n x : ℕ) : ℝ) / (∑ y, m y : ℕ) = _
    rw [hsum, Nat.cast_mul, Nat.cast_mul]
    have hNp : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    exact mul_div_mul_left _ _ hNp
  let W := Σ x, Fin (m x)
  let H : KGraph (k + 1) W := G.clone Sigma.fst
  have hcard : Fintype.card W = ∑ x, m x := by simp only [W, Fintype.card_sigma, Fintype.card_fin]
  have hHd : H.toPalette.CoordinateDegreeAtLeast
      (fun _ : W => 1 / (Fintype.card W : ℝ)) a := by
    have h := CoordinateDegreeAtLeast.uniformCountsClone m G.toPalette
      (by simpa only [hweight] using hnd)
    have hwEq : (uniformCountsWeight m : W → ℝ) =
        fun _ : W => 1 / (Fintype.card W : ℝ) := by
      funext x
      change (1 : ℝ) / (∑ y, m y : ℕ) = _
      rw [hcard]
    rw [← hwEq]
    change (G.clone (Sigma.fst : W → V)).toPalette.CoordinateDegreeAtLeast
      (uniformCountsWeight m) a
    rw [KGraph.toPalette_clone]
    exact h
  have hDense := H.testDense_singleton_of_coordinateDegree
    (by simpa only [hcard] using hm) s hHd
  let e := Fintype.equivFin W
  refine ⟨Fintype.card W, by simpa only [hcard] using hNm, H.relabel e, ?_,
    (hDense.mono_error hη.le).relabel e⟩
  intro i hcopy
  obtain ⟨f⟩ := hcopy
  apply hG i
  exact ⟨(G.cloneProjection Sigma.fst).comp ((H.relabelInverseEmbedding e).toHom.comp f.toHom)⟩

/-- The Lagrangian of every homomorphism-free graph is realized by the
single-coordinate test system. -/
theorem lagrangian_le_singleton_density
    {F : ∀ i, KGraph (k + 1) (C i)} (hF : ∀ i, (F i).edges.Nonempty)
    (G : KGraph (k + 1) V) (hG : HomFreeFamily F G) (s : Fin (k + 1)) :
    lagrangian G.toPalette ≤ density F (singletonCoordinate s) := by
  cases isEmpty_or_nonempty V with
  | inl hv =>
    let : IsEmpty V := hv
    simpa only [lagrangian_of_isEmpty] using density_nonneg hF (singletonCoordinate s)
  | inr hv =>
    let : Nonempty V := hv
    exact le_density_of_realizable_lt hF (lagrangian_le_one G.toPalette)
      (fun _ ha => realizable_singleton_of_lt_lagrangian G hG s ha)

/-- For every finite forbidden family, testing a single vertex coordinate
has exactly the usual ordinary Turán density. -/
theorem density_singleton_eq_ordinary [Fintype ι] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (F : ∀ i, KGraph (k + 1) (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (s : Fin (k + 1)) :
    density F (singletonCoordinate s) = OrdinaryDensity.density F := by
  apply le_antisymm (density_le_ordinary hF _)
  rw [OrdinaryDensity.density_eq_ordinaryDeficientCapacity F hF]
  apply FinitePalette.capacity_le
    (ordinaryDeficientModels_nonempty (fun i => (F i).toPalette)
      (fun i => toPalette_tuples_nonempty (hF i)))
  intro P hP
  let G := P.palette.toKGraph hP.2.1
  have hEq : G.toPalette = P.palette := toKGraph_toPalette hP.2.1 hP.2.2
  have hfree : HomFreeFamily F G :=
    (homFreeFamily_iff_deficient F G).mpr (by simpa only [hEq] using hP.1)
  simpa only [hEq] using lagrangian_le_singleton_density hF G hfree s

end SingletonTransfer.TestDensity
