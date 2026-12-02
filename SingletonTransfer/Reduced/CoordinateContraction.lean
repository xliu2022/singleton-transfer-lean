module

public import SingletonTransfer.Reduced.CoordinateRoundConclusion

/-!
# Minimum-coordinate-degree contraction of ternary reduced graphs

For every positive loss, one common class size is fixed before the desired
number of surviving indices. Actual repeated sample occurrences preserve
all constituent coordinate degrees, and projection preserves forbidden
reduced embeddings.
-/

@[expose] public section

namespace SingletonTransfer.ReducedGraph

open Reduced.Sampling

universe u

theorem exists_coordinate_contraction_subset {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ∀ m, 3 ≤ m →
      ∃ N₀ : ℕ, ∀ (I : Type u) [LinearOrder I] (Q : Finset I), N₀ ≤ Q.card →
        ∀ (R : ReducedGraph 3 I) (d : ℝ), R.CoordinateDense d →
          ∃ f : Fin m ↪o I, (∀ x, f x ∈ Q) ∧
            ∃ S : ∀ X, Fin s → Fin (R.size X),
              ∀ e : Face 3 (Fin m),
                (R.sampledConstituents S (Face.map f.toEmbedding e)).CoordinateDegreeAtLeast
                  (uniformWeight (Fin s)) (d - ε) := by
  obtain ⟨r, hr, hcollision⟩ := exists_round_count 3 hε
  norm_num only [Nat.choose, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceDiv, Nat.cast_ofNat] at hcollision
  have hδ : 0 < ε / (2 * (r : ℝ)) := by positivity
  obtain ⟨t, ht, η, hη, hbudget⟩ := exists_coordinate_sampling_parameters r hδ
  refine ⟨r * t, Nat.mul_pos hr ht, ?_⟩
  intro m hm
  obtain ⟨N₀, hN₀⟩ := exists_coordinate_rounds_subset ht hδ.le hη hbudget r le_rfl m hm
  refine ⟨N₀, ?_⟩
  intro I _ Q hQ R d hR
  obtain ⟨M, hMQ, hM, σ, hσ⟩ := hN₀ I Q hQ R d hR
  have hmM : 3 ≤ M.card := by rw [hM]; exact hm
  obtain ⟨e, _, he⟩ := Finset.exists_subset_card_eq hmM
  have hd := hR.le_one ⟨e, he⟩ (by decide)
  have hloss : (r : ℝ) * (ε / (2 * (r : ℝ))) = ε / 2 := by
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    field_simp
  have hfinal : d - ε ≤ d - r * (ε / (2 * (r : ℝ))) - 3 / (r : ℝ) := by
    rw [hloss]
    linarith only [hcollision]
  refine ⟨M.orderEmbOfFin hM, fun x => hMQ (M.orderEmbOfFin_mem hM x),
    R.concatenateRounds σ r, ?_⟩
  intro e i a _
  apply hfinal.trans (hσ.concatenated_coordinateDegree_lower hr ht hd hδ.le _ ?_ i a)
  intro x hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
  exact M.orderEmbOfFin_mem hM y

/-- The full quantifier order of minimum-degree contraction: the common
class size depends only on the loss, and the ambient index threshold may
then depend on the requested number of indices. -/
theorem exists_coordinate_contraction {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ∀ m, 3 ≤ m →
      ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
        ∀ (R : ReducedGraph 3 (Fin n)) (d : ℝ), R.CoordinateDense d →
          ∃ f : Fin m ↪o Fin n, ∃ S : ∀ X, Fin s → Fin (R.size X),
            ∀ e : Face 3 (Fin m),
              (R.sampledConstituents S (Face.map f.toEmbedding e)).CoordinateDegreeAtLeast
                (uniformWeight (Fin s)) (d - ε) := by
  obtain ⟨s, hs, hcontract⟩ := exists_coordinate_contraction_subset.{0} hε
  refine ⟨s, hs, ?_⟩
  intro m hm
  obtain ⟨N₀, hN₀⟩ := hcontract m hm
  refine ⟨N₀, ?_⟩
  intro n hn R d hR
  obtain ⟨f, _, S, hS⟩ := hN₀ (Fin n) Finset.univ (by simpa using hn) R d hR
  exact ⟨f, S, hS⟩

end SingletonTransfer.ReducedGraph
