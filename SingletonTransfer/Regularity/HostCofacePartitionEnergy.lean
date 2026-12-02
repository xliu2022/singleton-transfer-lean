module

public import SingletonTransfer.Regularity.HostSubfaceEditMass
public import SingletonTransfer.Regularity.WeightedColourEnergy

/-!
# Actual lower-face errors in one fixed-host colour potential

The old and new partitions may have unrelated label types. A decoder's
actual error set is contained in the cofaces of actual lower-rank source
errors together with an explicitly supplied exceptional set. Keeping the
original source unchanged, the resulting energy loss is derived from this
set containment and the original-host weights. No energy inequality is a
hypothesis, and no order on the original host vertices is required.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open scoped BigOperators
open WeightedKernel

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {V : Type u} [Fintype V] [DecidableEq V] {k : ℕ}

omit [DecidableEq V] in
/-- Actual uniform hypergraph edges have their exact original-host mass. -/
theorem mass_hostEdgeWeight_graph (G : KGraph k V) :
    mass (hostEdgeWeight k) G.edges =
      (k.factorial : ℝ) * G.edges.card / (Fintype.card V : ℝ) ^ k := by
  unfold mass
  calc
    _ = ∑ _E ∈ G.edges, (k.factorial : ℝ) / (Fintype.card V : ℝ) ^ k := by
      apply Finset.sum_congr rfl
      intro E hE
      simp only [hostEdgeWeight, G.uniform E hE, ite_true]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- The actual coface error mass costs only the rank factor. -/
theorem mass_host_cofaceClosure_le (G : KGraph (k - 1) V) (hk : 0 < k)
    (hN : 0 < Fintype.card V) :
    mass (hostEdgeWeight k) (cofaceClosure G hk).edges ≤
      (k : ℝ) * mass (hostEdgeWeight (k - 1)) G.edges := by
  simpa only [mass_hostEdgeWeight_graph] using normalized_cofaceClosure_le G hk hN

variable {K : Type v}

/-- Full original-host source edit counts bound their actual coface mass. -/
theorem mass_host_coface_source_edits_le (L L' : Finset V → K)
    (hk : 0 < k) (hN : 0 < Fintype.card V) :
    mass (hostEdgeWeight k) (cofaceClosure (sourceEditGraph (k - 1) L L') hk).edges ≤
      (k : ℝ) * ((k - 1).factorial * ((changedLabels L L').card : ℝ) /
        (Fintype.card V : ℝ) ^ (k - 1)) := by
  simpa only [mass_hostEdgeWeight_graph] using
    normalized_coface_source_edits_le L L' hk hN

variable {A : Type w} {B : Type z} {C : Type t}
  [Fintype A] [Fintype B] [Fintype C]

/-- A genuine decoder-error containment gives the fixed-host energy loss.
The source H is identical before and after the partition change. -/
theorem partitionColourEnergy_host_le_of_coface_decoder_errors
    (p : Finset V → A) (q : Finset V → B) (decode : B → A) (H : Finset V → C)
    (L L' : Finset V → K) (collision : Finset (Finset V))
    (hk : 0 < k) (hN : 0 < Fintype.card V)
    (herrors : changedLabels p (decode ∘ q) ⊆
      (cofaceClosure (sourceEditGraph (k - 1) L L') hk).edges ∪ collision) :
    partitionColourEnergy (hostEdgeWeight k) p H ≤
      partitionColourEnergy (hostEdgeWeight k) q H +
        (2 * Fintype.card C * k) *
          ((k - 1).factorial * ((changedLabels L L').card : ℝ) /
            (Fintype.card V : ℝ) ^ (k - 1)) +
        2 * Fintype.card C * mass (hostEdgeWeight k) collision := by
  have hmass : mass (hostEdgeWeight k) (changedLabels p (decode ∘ q)) ≤
      (k : ℝ) * ((k - 1).factorial * ((changedLabels L L').card : ℝ) /
        (Fintype.card V : ℝ) ^ (k - 1)) + mass (hostEdgeWeight k) collision := by
    exact (mass_mono (hostEdgeWeight_nonneg k) herrors).trans
      ((mass_union_le (hostEdgeWeight_nonneg k) _ _).trans
        (add_le_add (mass_host_coface_source_edits_le L L' hk hN) le_rfl))
  have henergy := partitionColourEnergy_le_of_decoder_source_edit
    (hostEdgeWeight_nonneg k) p q decode H H
  have hsame : changedLabels H H = ∅ := by
    ext E
    simp only [mem_changedLabels, ne_self_iff_false, Finset.notMem_empty]
  have hzero : mass (hostEdgeWeight (A := V) k) ∅ = 0 := Finset.sum_empty
  rw [hsame, hzero, mul_zero, add_zero] at henergy
  calc
    _ ≤ partitionColourEnergy (hostEdgeWeight k) q H +
        2 * Fintype.card C * mass (hostEdgeWeight k) (changedLabels p (decode ∘ q)) := henergy
    _ ≤ partitionColourEnergy (hostEdgeWeight k) q H +
        2 * Fintype.card C * ((k : ℝ) *
          ((k - 1).factorial * ((changedLabels L L').card : ℝ) /
            (Fintype.card V : ℝ) ^ (k - 1)) + mass (hostEdgeWeight k) collision) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass (by positivity))
    _ = _ := by ring

/-- Pair errors cost six times the source-colour count in the triple
potential, plus the actual separately identified collision mass. -/
theorem partitionColourEnergy_host_triple_le_of_pair_errors
    (p : Finset V → A) (q : Finset V → B) (decode : B → A) (H : Finset V → C)
    (L L' : Finset V → K) (collision : Finset (Finset V))
    (hN : 0 < Fintype.card V)
    (herrors : changedLabels p (decode ∘ q) ⊆
      (cofaceClosure (sourceEditGraph 2 L L') (by decide : 0 < 3)).edges ∪ collision) :
    partitionColourEnergy (hostEdgeWeight 3) p H ≤
      partitionColourEnergy (hostEdgeWeight 3) q H +
        (6 * Fintype.card C) *
          (2 * ((changedLabels L L').card : ℝ) / (Fintype.card V : ℝ) ^ 2) +
        2 * Fintype.card C * mass (hostEdgeWeight 3) collision := by
  have h := partitionColourEnergy_host_le_of_coface_decoder_errors
    p q decode H L L' collision (by decide : 0 < 3) hN herrors
  norm_num only [Nat.reduceSub, Nat.factorial, Nat.cast_ofNat, Nat.cast_mul] at h
  convert h using 1
  ring

end SingletonTransfer.Regularity.VertexRefinement
