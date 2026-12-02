module

public import SingletonTransfer.Constructions.CoordinateJoinCounts
public import SingletonTransfer.Density.Test

/-! # Finite test-density lower bounds for the actual coordinate join -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoordinateJoin

open TestSystem

attribute [local instance] Classical.propDecidable

universe u

variable {k q t : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- The data deficit and each independent-part deficit are paid by the same
per-prefix budget.  Only actual colliding tuples remain as an error term. -/
theorem test_count_lower (G : KGraph k V) {S : TestSystem k} {a η b : ℝ}
    (hG : G.TestDense S a η) (f : Fin k) (hf : Avoids S f) (i₀ : OtherPositions f)
    (hdata : (1 - a) * Fintype.card V ≤ (1 - b) * Fintype.card (Vertex V q t))
    (hroot : (t : ℝ) ≤ (1 - b) * Fintype.card (Vertex V q t))
    (Q : Relations S (Vertex V q t)) :
    b * (domain S Q).card - η * (Fintype.card V : ℝ) ^ k -
        (collisionTuples k (Vertex V q t)).card ≤ edgeCount (graph G q t) S Q := by
  have hsplit := test_domain_card_le G Q f hf i₀
  have hsplitR : ((domain S Q).card : ℝ) ≤ edgeCount (graph G q t) S Q +
      (collisionTuples k (Vertex V q t)).card +
      ((domain S (Q.pull Sum.inl)).card : ℝ) - edgeCount G S (Q.pull Sum.inl) +
      (t : ℝ) * (rootPrefixes f (prefixDomain S Q f hf)).card := by
    have hsub := edgeCount_le_domain_card G S (Q.pull Sum.inl)
    have hcast : ((domain S Q).card : ℝ) ≤ edgeCount (graph G q t) S Q +
        (collisionTuples k (Vertex V q t)).card +
        ((domain S (Q.pull Sum.inl)).card - edgeCount G S (Q.pull Sum.inl) : ℕ) +
        (t : ℝ) * (rootPrefixes f (prefixDomain S Q f hf)).card := by
      exact_mod_cast hsplit
    rw [Nat.cast_sub hsub] at hcast
    linarith
  have hmain := hG (Q.pull Sum.inl)
  have hparts : ((prefixDomain S (Q.pull Sum.inl) f hf).card : ℝ) +
      (rootPrefixes f (prefixDomain S Q f hf)).card ≤
        (prefixDomain S Q f hf).card := by
    exact_mod_cast prefix_card_data_add_roots_le Q f hf i₀
  have hL : 0 ≤ (1 - b) * Fintype.card (Vertex V q t) :=
    (Nat.cast_nonneg t).trans hroot
  have hdata' := mul_le_mul_of_nonneg_right hdata
    (Nat.cast_nonneg (prefixDomain S (Q.pull Sum.inl) f hf).card : (0 : ℝ) ≤ _)
  have hroot' := mul_le_mul_of_nonneg_right hroot
    (Nat.cast_nonneg (rootPrefixes f (prefixDomain S Q f hf)).card : (0 : ℝ) ≤ _)
  have htotal := mul_le_mul_of_nonneg_left hparts hL
  rw [card_domain_eq Q f hf, card_domain_eq (Q.pull Sum.inl) f hf,
    Nat.cast_mul, Nat.cast_mul] at hsplitR
  rw [card_domain_eq (Q.pull Sum.inl) f hf, Nat.cast_mul] at hmain
  rw [card_domain_eq Q f hf, Nat.cast_mul]
  nlinarith

/-- A numerical bound on the actual collision set gives the advertised
finite test-density estimate. -/
theorem testDense_of_deficit_bounds (G : KGraph k V) {S : TestSystem k}
    {a η b ε : ℝ} (hG : G.TestDense S a η) (hη : 0 ≤ η)
    (f : Fin k) (hf : Avoids S f) (i₀ : OtherPositions f)
    (hdata : (1 - a) * Fintype.card V ≤ (1 - b) * Fintype.card (Vertex V q t))
    (hroot : (t : ℝ) ≤ (1 - b) * Fintype.card (Vertex V q t))
    (hcollision : ((collisionTuples k (Vertex V q t)).card : ℝ) ≤
      ε * (Fintype.card (Vertex V q t) : ℝ) ^ k) :
    (graph G q t).TestDense S b (η + ε) := by
  intro Q
  have hmain := test_count_lower G hG f hf i₀ hdata hroot Q
  have hcard : (Fintype.card V : ℝ) ≤ Fintype.card (Vertex V q t) := by
    rw [vertex_card, Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have herror := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard k) hη
  nlinarith

end SingletonTransfer.CoordinateJoin
