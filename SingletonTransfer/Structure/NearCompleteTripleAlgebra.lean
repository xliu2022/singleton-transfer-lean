module

public import SingletonTransfer.Structure.FiniteVertexDeletion
public import SingletonTransfer.Constructions.RootDistinctMass
public import SingletonTransfer.Palette.Lagrangian
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

/-!
# Actual complete triples, complements, and finite weighted incidence sums

All polynomials in this file refer to the genuine unordered edges of the
finite hypergraphs, with the normalization factor `3!` retained.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.NearComplete

open KGraph Palette
open scoped BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def completeTriple (V : Type u) [Fintype V] [DecidableEq V] : KGraph 3 V where
  edges := Finset.univ.powersetCard 3
  uniform := fun _ he => (Finset.mem_powersetCard.mp he).2

def tripleComplement (S : KGraph 3 V) : KGraph 3 V where
  edges := (completeTriple V).edges \ S.edges
  uniform := fun _ he => (completeTriple V).uniform _ (Finset.mem_sdiff.mp he).1

theorem edges_subset_completeTriple (S : KGraph 3 V) :
    S.edges ⊆ (completeTriple V).edges := by
  intro e he
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.uniform e he⟩

theorem weightedValue_tripleComplement (S : KGraph 3 V) (x : V → ℝ) :
    weightedValue (tripleComplement S).toPalette x =
      weightedValue (completeTriple V).toPalette x - weightedValue S.toPalette x := by
  simp only [weightedValue_toPalette]
  rw [show (tripleComplement S).edges = (completeTriple V).edges \ S.edges from rfl,
    Finset.sum_sdiff_eq_sub (edges_subset_completeTriple S)]
  ring

/-- Weighted incidence double counting for the actual unordered edges. -/
theorem sum_edges_sum_vertices (S : KGraph 3 V) (f : V → ℝ) :
    (∑ e ∈ S.edges, ∑ v ∈ e, f v) = ∑ v : V, (S.vertexDegree v : ℝ) * f v := by
  classical
  calc
    _ = ∑ e ∈ S.edges, ∑ v : V, if v ∈ e then f v else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ v : V, ∑ e ∈ S.edges, if v ∈ e then f v else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, vertexDegree, vertexEdges]

theorem sum_edges_sum_vertices_regular (S : KGraph 3 V)
    (hdeg : ∀ v, S.vertexDegree v = 3) (f : V → ℝ) :
    (∑ e ∈ S.edges, ∑ v ∈ e, f v) = 3 * ∑ v : V, f v := by
  rw [sum_edges_sum_vertices]
  simp only [hdeg, Nat.cast_ofNat, Finset.mul_sum]

theorem card_edges_regular (S : KGraph 3 V) (hdeg : ∀ v, S.vertexDegree v = 3) :
    S.edges.card = Fintype.card V := by
  have h := sum_edges_sum_vertices_regular S hdeg (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ] at h
  have hs : (∑ e ∈ S.edges, (e.card : ℝ)) = (S.edges.card : ℝ) * 3 := by
    calc
      _ = ∑ _e ∈ S.edges, (3 : ℝ) := Finset.sum_congr rfl (fun e he => by simp only [S.uniform e he, Nat.cast_ofNat])
      _ = _ := by simp
  rw [hs] at h
  exact_mod_cast (by linarith only [h] : (S.edges.card : ℝ) = Fintype.card V)

omit [DecidableEq V] in
private theorem sum_fun_fin_succ {n : ℕ} (g : (Fin (n + 1) → V) → ℝ) :
    (∑ t, g t) = ∑ x : V, ∑ t : Fin n → V, g (Fin.cons x t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => V)).sum_comp g,
    Fintype.sum_prod_type]
  rfl

omit [DecidableEq V] in
private theorem sum_fun_fin_three (g : (Fin 3 → V) → ℝ) :
    (∑ t, g t) = ∑ a : V, ∑ b : V, ∑ c : V, g ![a, b, c] := by
  simp only [sum_fun_fin_succ, Fintype.sum_unique]
  rfl

theorem weightedValue_completeTriple_sum (x : V → ℝ) :
    weightedValue (completeTriple V).toPalette x =
      ∑ a : V, ∑ b : V, ∑ c : V,
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then x a * x b * x c else 0 := by
  classical
  rw [weightedValue, toPalette, Finset.sum_filter, sum_fun_fin_three]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  simp [completeTriple, tupleEdge, Fin.univ_succ,
    Finset.card_triple_eq_three_iff, mul_assoc]

/-- The exact complete-three-graph polynomial, valid even for signed weights. -/
theorem weightedValue_completeTriple (x : V → ℝ) :
    weightedValue (completeTriple V).toPalette x =
      (∑ v, x v) ^ 3 - 3 * (∑ v, x v) * (∑ v, x v ^ 2) + 2 * ∑ v, x v ^ 3 := by
  classical
  rw [weightedValue_completeTriple_sum]
  have he (a b c : V) :
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then x a * x b * x c else 0) =
        x a * x b * x c - (if a = b then x a * x b * x c else 0) -
        (if a = c then x a * x b * x c else 0) -
        (if b = c then x a * x b * x c else 0) +
        2 * (if a = b ∧ b = c then x a * x b * x c else 0) := by
    by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c <;>
      (simp_all; try ring)
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ite_and, Finset.sum_const_zero, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring_nf
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

end SingletonTransfer.Structure.NearComplete
