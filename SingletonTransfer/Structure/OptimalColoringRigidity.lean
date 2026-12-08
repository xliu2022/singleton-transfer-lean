module

public import SingletonTransfer.Hypergraph.Relabel
public import SingletonTransfer.Hypergraph.EdgeDensity
public import SingletonTransfer.Palette.Lagrangian
public import SingletonTransfer.Weighted.SupportedCoupling
public import Mathlib.Tactic

/-!
# Equality in an optimal finite template coloring

Push the source probability weights through the actual graph homomorphism.
If the target has a unique uniform optimizer, every target color has positive
mass.  The source order bound then forces a bijection.  The original weights
are uniform as well, and equality of their actual edge polynomials forces
the relabelled source to be the entire target graph.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open KGraph Palette
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {k m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- Optimizing before a genuine coloring also optimizes its pushed weights. -/
theorem pushWeight_eq_uniform_of_optimal_coloring
    (G : KGraph k V) (T : KGraph k (Fin m)) (f : KGraph.Hom G T)
    (w : V → ℝ) (hw : IsProbabilityWeight w)
    (hopt : weightedValue G.toPalette w = lagrangian T.toPalette)
    (hunique : ∀ x : Fin m → ℝ, IsProbabilityWeight x →
      weightedValue T.toPalette x = lagrangian T.toPalette → x = fun _ => 1 / (m : ℝ)) :
    pushWeight f w = fun _ => 1 / (m : ℝ) := by
  apply hunique _ (hw.pushWeight f)
  apply le_antisymm (weightedValue_le_lagrangian _ (hw.pushWeight f))
  rw [← hopt]
  exact f.toPalette.weightedValue_le hw.1

omit [DecidableEq V] in
/-- A positive uniform pushforward gives an actual preimage of each target vertex. -/
theorem surjective_of_uniform_pushWeight (hm : 0 < m)
    (f : V → Fin m) (w : V → ℝ)
    (hpush : pushWeight f w = fun _ => 1 / (m : ℝ)) : Function.Surjective f := by
  intro y
  apply WeightedChannel.exists_preimage_of_pushWeight_ne_zero f w y
  rw [hpush]
  exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))

/-- Every optimal coloring from at most `m` vertices is the full target
isomorphism, and the source weighting is exactly uniform. -/
theorem optimal_coloring_rigidity (hm : 0 < m)
    (G : KGraph k V) (T : KGraph k (Fin m)) (f : KGraph.Hom G T)
    (w : V → ℝ) (hw : IsProbabilityWeight w)
    (hcard : Fintype.card V ≤ m)
    (hopt : weightedValue G.toPalette w = lagrangian T.toPalette)
    (hunique : ∀ x : Fin m → ℝ, IsProbabilityWeight x →
      weightedValue T.toPalette x = lagrangian T.toPalette → x = fun _ => 1 / (m : ℝ)) :
    ∃ e : V ≃ Fin m, (∀ v, e v = f v) ∧
      w = (fun _ => 1 / (m : ℝ)) ∧ G.relabel e = T := by
  have hpush := pushWeight_eq_uniform_of_optimal_coloring G T f w hw hopt hunique
  have hsurj := surjective_of_uniform_pushWeight hm f w hpush
  have hc : Fintype.card V = m := le_antisymm hcard
    (by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective f hsurj)
  have hinj : Function.Injective f :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivFinOfCardEq hc)).mpr hsurj
  let e : V ≃ Fin m := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hweight : w = fun _ => 1 / (m : ℝ) := by
    funext v
    have heval : pushWeight f w (f v) = w v := by
      simp only [pushWeight, Finset.sum_filter, hinj.eq_iff]
      simp
    have h := congrFun hpush (f v)
    rw [heval] at h
    exact h
  have htarget : weightedValue T.toPalette (pushWeight f w) = lagrangian T.toPalette := by
    apply le_antisymm (weightedValue_le_lagrangian _ (hw.pushWeight f))
    rw [← hopt]
    exact f.toPalette.weightedValue_le hw.1
  have hval : G.uniformValue = T.uniformValue := by
    calc
      G.uniformValue = weightedValue G.toPalette w := by
        simp only [uniformValue, hweight, hc]
      _ = lagrangian T.toPalette := hopt
      _ = T.uniformValue := by
        rw [← htarget, hpush]
        simp only [uniformValue, Fintype.card_fin]
  have hcount : G.edges.card = T.edges.card := by
    rw [uniformValue_eq, uniformValue_eq, hc, Fintype.card_fin] at hval
    have hd : (m : ℝ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
    have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hn := (div_left_inj' hd).mp hval
    exact_mod_cast (mul_left_cancel₀ hf hn)
  refine ⟨e, fun _ => rfl, hweight, KGraph.ext ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    exact f.map_edge a ha
  · rw [card_edges_relabel, hcount]

/-- The same argument determines the source order, including isolated vertices. -/
theorem card_eq_of_optimal_coloring (hm : 0 < m)
    (G : KGraph k V) (T : KGraph k (Fin m)) (f : KGraph.Hom G T)
    (w : V → ℝ) (hw : IsProbabilityWeight w)
    (hcard : Fintype.card V ≤ m)
    (hopt : weightedValue G.toPalette w = lagrangian T.toPalette)
    (hunique : ∀ x : Fin m → ℝ, IsProbabilityWeight x →
      weightedValue T.toPalette x = lagrangian T.toPalette → x = fun _ => 1 / (m : ℝ)) :
    Fintype.card V = m := by
  obtain ⟨e, _⟩ := optimal_coloring_rigidity hm G T f w hw hcard hopt hunique
  simpa only [Fintype.card_fin] using Fintype.card_congr e

end SingletonTransfer.Structure
