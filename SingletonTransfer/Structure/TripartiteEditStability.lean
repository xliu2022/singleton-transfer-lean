module

public import SingletonTransfer.Structure.TripartiteRealization
public import SingletonTransfer.Structure.RecoveredDataDensity

/-!
# From few non-transversal edges to the balanced tripartite template

Only the actual one-sided edge difference is needed. The sharp tripartite
edge bound controls the missing transversal edges; near-extremality then
balances the parts and gives true edit convergence to the fixed template.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open scoped symmDiff
attribute [local instance] Classical.propDecidable

universe u
variable {k : ℕ} {V : Type u} [DecidableEq V]

theorem edgeDisagreement_add_card_eq (G T : KGraph k V) :
    edgeDisagreement G T + G.edges.card = T.edges.card + 2 * (G.edges \ T.edges).card := by
  have hd : Disjoint (G.edges \ T.edges) (T.edges \ G.edges) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp hf).1
  rw [edgeDisagreement, Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
  have hg := Finset.card_sdiff_add_card_inter G.edges T.edges
  have ht := Finset.card_sdiff_add_card_inter T.edges G.edges
  rw [Finset.inter_comm T.edges G.edges] at ht
  omega

variable [Fintype V]

theorem labeledEditDistance_eq_uniformValue_sub_add_sdiff (G T : KGraph k V) :
    labeledEditDistance G T = T.uniformValue - G.uniformValue +
      2 * editScale k V * ((G.edges \ T.edges).card : ℝ) := by
  have hc : (edgeDisagreement G T : ℝ) =
      (T.edges.card : ℝ) - G.edges.card + 2 * (G.edges \ T.edges).card := by
    have h : (edgeDisagreement G T : ℝ) + G.edges.card =
        (T.edges.card : ℝ) + 2 * (G.edges \ T.edges).card := by
      exact_mod_cast edgeDisagreement_add_card_eq G T
    linarith
  rw [labeledEditDistance, hc, uniformValue_eq, uniformValue_eq, editScale]
  ring

end SingletonTransfer.KGraph

namespace SingletonTransfer.Structure

open KGraph Constructions Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

theorem tripartiteGraph_uniformValue_le {n : ℕ} (label : Fin n → Fin 3) :
    (tripartiteGraph label).uniformValue ≤ (2 / 9 : ℝ) := by
  by_cases hn : 0 < n
  · exact ((tripartiteGraph label).uniformValue_le_lagrangian
      (by simpa only [Fintype.card_fin] using hn)).trans
      (tripartiteGraph_cancellative label).lagrangian_le_two_ninths
  · have hz : n = 0 := by omega
    rw [uniformValue_eq]
    simp only [Fintype.card_fin, hz, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), div_zero]
    norm_num

theorem labeledEditDistance_tripartite_le {n : ℕ}
    (G : KGraph 3 (Fin n)) (label : Fin n → Fin 3) :
    labeledEditDistance G (tripartiteGraph label) ≤ (2 / 9 : ℝ) - G.uniformValue +
      12 * (((G.edges \ (tripartiteGraph label).edges).card : ℝ) / (n : ℝ)^3) := by
  rw [labeledEditDistance_eq_uniformValue_sub_add_sdiff]
  have ht := tripartiteGraph_uniformValue_le label
  have hs : 2 * editScale 3 (Fin n) *
      ((G.edges \ (tripartiteGraph label).edges).card : ℝ) =
      12 * (((G.edges \ (tripartiteGraph label).edges).card : ℝ) / (n : ℝ)^3) := by
    norm_num only [editScale, Nat.factorial, Fintype.card_fin, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat]
    ring
  rw [hs]
  linarith

/-- The finite one-sided non-transversal-edge conclusion suffices for the
full labelled edit estimate and for balancing all three parts. -/
theorem tendsto_editDistance_balanced_of_few_nontransversal_pos
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hpos : ∀ j, 0 < N j)
    (G : ∀ j, KGraph 3 (Fin (N j))) (label : ∀ j, Fin (N j) → Fin 3)
    (hnear : Tendsto (fun j => (G j).uniformValue) atTop (𝓝 (2 / 9 : ℝ)))
    (hbad : Tendsto (fun j =>
      (((G j).edges \ (tripartiteGraph (label j)).edges).card : ℝ) / (N j : ℝ)^3)
        atTop (𝓝 0)) :
    Tendsto (fun j => editDistance (G j)
      (balancedTripartiteTemplate.realization (N j))) atTop (𝓝 0) := by
  have hb : Tendsto (fun j => (2 / 9 : ℝ) - (G j).uniformValue +
      12 * ((((G j).edges \ (tripartiteGraph (label j)).edges).card : ℝ) / (N j : ℝ)^3))
      atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero, zero_add] using
      (hnear.const_sub (2 / 9 : ℝ)).add (hbad.const_mul 12)
  have hlabel : Tendsto (fun j => labeledEditDistance (G j) (tripartiteGraph (label j)))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => mul_nonneg editScale_nonneg (Nat.cast_nonneg _))
      (fun j => labeledEditDistance_tripartite_le (G j) (label j)) hb
  have htri : Tendsto (fun j => (tripartiteGraph (label j)).uniformValue)
      atTop (𝓝 (2 / 9 : ℝ)) :=
    tendsto_uniformValue_of_labeledEditDistance G (fun j => tripartiteGraph (label j)) hnear hlabel
  have hbalanced := tendsto_editDistance_tripartite_balanced N hN hpos label htri
  have hsmall : Tendsto (fun j => editDistance (G j) (tripartiteGraph (label j)))
      atTop (𝓝 0) := squeeze_zero (fun _ => editDistance_nonneg _ _)
        (fun _ => editDistance_le_labeled _ _) hlabel
  exact squeeze_zero (fun _ => editDistance_nonneg _ _)
    (fun j => editDistance_triangle (G j) (tripartiteGraph (label j))
      (balancedTripartiteTemplate.realization (N j)))
    (by simpa only [zero_add] using hsmall.add hbalanced)

/-- The same edit conclusion allows every diverging order sequence,
including finitely many initial empty graphs. -/
theorem tendsto_editDistance_balanced_of_few_nontransversal
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (G : ∀ j, KGraph 3 (Fin (N j))) (label : ∀ j, Fin (N j) → Fin 3)
    (hnear : Tendsto (fun j => (G j).uniformValue) atTop (𝓝 (2 / 9 : ℝ)))
    (hbad : Tendsto (fun j =>
      (((G j).edges \ (tripartiteGraph (label j)).edges).card : ℝ) / (N j : ℝ)^3)
        atTop (𝓝 0)) :
    Tendsto (fun j => editDistance (G j)
      (balancedTripartiteTemplate.realization (N j))) atTop (𝓝 0) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hN.eventually (eventually_ge_atTop 1))
  apply (tendsto_add_atTop_iff_nat J).mp
  exact tendsto_editDistance_balanced_of_few_nontransversal_pos
    (fun j => N (j + J)) (hN.comp (tendsto_add_atTop_nat J))
    (fun j => by have := hJ (j + J) (by omega); omega)
    (fun j => G (j + J)) (fun j => label (j + J))
    (hnear.comp (tendsto_add_atTop_nat J)) (hbad.comp (tendsto_add_atTop_nat J))

end SingletonTransfer.Structure
