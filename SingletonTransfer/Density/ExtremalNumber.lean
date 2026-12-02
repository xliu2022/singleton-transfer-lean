module

public import SingletonTransfer.Density.Extremal
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The integer extremal codegree number

For n≥2, `extremalNumber F n` is exactly the largest integer lower bound on
all pair codegrees in an F-free n-vertex graph.  Its normalized value agrees
with the finite supremum used in the convergence proof. Values at n=0,1
are capped at n and have no effect on the limit.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.CodegreeDensity

open ThreeGraph

universe u
variable {V : Type u} [DecidableEq V]

/-- The finite set of realizable integer minimum-codegree bounds. -/
def achievableCodegrees (F : ThreeGraph V) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter (fun k =>
    ∃ G : ThreeGraph (Fin n), G.Free F ∧ G.HasMinCodegree (k : ℝ))

@[simp] theorem mem_achievableCodegrees {F : ThreeGraph V} {n k : ℕ} :
    k ∈ achievableCodegrees F n ↔ k ≤ n ∧
      ∃ G : ThreeGraph (Fin n), G.Free F ∧ G.HasMinCodegree (k : ℝ) := by
  classical
  simp [achievableCodegrees]

/-- The finite extremal minimum-codegree number. -/
def extremalNumber (F : ThreeGraph V) (n : ℕ) : ℕ :=
  (achievableCodegrees F n).sup id

theorem achievableCodegrees_nonempty {F : ThreeGraph V} (hF : F.edges.Nonempty) (n : ℕ) :
    (achievableCodegrees F n).Nonempty := by
  refine ⟨0, mem_achievableCodegrees.mpr ⟨Nat.zero_le n, ?_⟩⟩
  exact ⟨ThreeGraph.empty (Fin n), empty_free hF _, by simpa using hasMinCodegree_zero (ThreeGraph.empty (Fin n))⟩

theorem extremalNumber_le (F : ThreeGraph V) (n : ℕ) : extremalNumber F n ≤ n := by
  apply Finset.sup_le
  intro k hk
  exact (mem_achievableCodegrees.mp hk).1

theorem le_extremalNumber {F : ThreeGraph V} {n k : ℕ} (hk : k ≤ n)
    (G : ThreeGraph (Fin n)) (hfree : G.Free F) (hG : G.HasMinCodegree (k : ℝ)) :
    k ≤ extremalNumber F n :=
  Finset.le_sup (f := id) (mem_achievableCodegrees.mpr ⟨hk, G, hfree, hG⟩)

/-- The maximum is attained by a concrete finite host. -/
theorem extremalNumber_attained {F : ThreeGraph V} (hF : F.edges.Nonempty) (n : ℕ) :
    ∃ G : ThreeGraph (Fin n), G.Free F ∧ G.HasMinCodegree (extremalNumber F n : ℝ) := by
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup (achievableCodegrees F n)
    (achievableCodegrees_nonempty hF n) id
  have he' : extremalNumber F n = k := he
  rw [he']
  exact (mem_achievableCodegrees.mp hk).2

/-- For genuine pair codegrees the cap at n does not restrict the maximum. -/
theorem codegree_bound_le_extremalNumber {F : ThreeGraph V} {n k : ℕ}
    (hn : 2 ≤ n) (G : ThreeGraph (Fin n)) (hfree : G.Free F)
    (hG : G.HasMinCodegree (k : ℝ)) : k ≤ extremalNumber F n := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hxy : x ≠ y := by intro h; have h' := congrArg Fin.val h; simp [x,y] at h'
  have hkl : k ≤ G.codegree x y := by exact_mod_cast hG x y hxy
  have hkn : k ≤ n := by
    have hc := G.codegree_le_card x y
    simpa using hkl.trans hc
  exact le_extremalNumber hkn G hfree hG

/-- Agreement with the usual normalized finite extremal codegree. -/
theorem finiteDensity_eq_extremalNumber_div {F : ThreeGraph V}
    (hF : F.edges.Nonempty) {n : ℕ} (hn : 0 < n) :
    finiteDensity F n = (extremalNumber F n : ℝ) / n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply le_antisymm
  · apply csSup_le (finiteAdmissible_nonempty hF n)
    intro a ha
    obtain ⟨G, hfree, hG⟩ := ha.2.2
    let k : ℕ := ⌈a * (n : ℝ)⌉₊
    have hkn : k ≤ n := Nat.ceil_le.mpr (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha.2.1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
    have hGk : G.HasMinCodegree (k : ℝ) := by
      intro x y hxy
      exact_mod_cast (Nat.ceil_le.mpr (hG x y hxy) : k ≤ G.codegree x y)
    have hkext : k ≤ extremalNumber F n := le_extremalNumber hkn G hfree hGk
    apply (le_div_iff₀ hnR).mpr
    have hceil : a * (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    exact hceil.trans (by exact_mod_cast hkext)
  · apply le_finiteDensity
    obtain ⟨G, hfree, hG⟩ := extremalNumber_attained hF n
    refine ⟨div_nonneg (Nat.cast_nonneg _) hnR.le, ?_, G, hfree, ?_⟩
    · apply (div_le_one hnR).mpr
      exact_mod_cast extremalNumber_le F n
    · simpa only [div_mul_cancel₀ _ (ne_of_gt hnR)] using hG

/-- Once sampling is proved, the standard integer extremal sequence converges. -/
theorem tendsto_extremalNumber_div_of_sampling (sampling : SamplingStatement)
    {F : ThreeGraph V} (hF : F.edges.Nonempty) :
    Filter.Tendsto (fun n : ℕ => (extremalNumber F n : ℝ) / n)
      Filter.atTop (nhds (density F)) := by
  apply Filter.Tendsto.congr' _ (tendsto_finiteDensity_of_sampling sampling hF)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact finiteDensity_eq_extremalNumber_div hF (by omega)

end SingletonTransfer.CodegreeDensity
