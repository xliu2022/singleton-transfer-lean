module

public import SingletonTransfer.Hypergraph.PuncturedLinks
public import SingletonTransfer.Weighted.PrescribedRetainedImages
public import SingletonTransfer.Weighted.SupportedCoupling

/-! # Actual two-position completion laws in one pinned coordinate -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Finset InjectionChannel PrescribedInjection WeightedKernel Reduced.Sampling

universe u

attribute [local instance] Classical.propDecidable

variable {X : Type u} [Fintype X] [DecidableEq X] {k : ℕ} {S : Finset (Fin k)}

def pinnedCompletionRelation (G : KGraph k X) (a : S ↪ X) (p q : Fin k)
    (b : Fin (retainedCount S (twoRest p q)) ↪ FreeVal a) (x y : X) : Prop :=
  insert x (insert y (used (retainedValues a (twoRest p q) b))) ∈ G.edges

theorem exists_pinned_local_completion (G : KGraph k X) {r : ℝ}
    (hG : G.HasMinCodegree ((1 - r) * Fintype.card X)) (hr : 0 < r) (hr3 : r ≤ 1 / 3)
    (hn : k ≤ Fintype.card X) (a : S ↪ X) (p q : Fin k) (hpq : p ≠ q)
    (hnot : ¬ (p ∈ S ∧ q ∈ S))
    (b : Fin (retainedCount S (twoRest p q)) ↪ FreeVal a) :
    ∃ μ ν : X → ℝ, Palette.IsProbabilityWeight μ ∧ Palette.IsProbabilityWeight ν ∧
      WeightedChannel.MixingCoupling μ ν (G.pinnedCompletionRelation a p q b) (3 * r) ∧
      (∀ f : X → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        mean (conditionalLaw a p (twoRest p q) b) f ≤ mean μ f + (if q ∈ S then r else 0)) ∧
      (∀ f : X → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        mean (conditionalLaw a q (twoRest p q) b) f ≤ mean ν f + (if p ∈ S then r else 0)) := by
  have hnpos : 0 < Fintype.card X := lt_of_lt_of_le (Nat.zero_lt_of_lt p.isLt) hn
  have hr1 : r < 1 := by linarith only [hr3]
  have hrest : (twoRest p q).card + 2 = k := by
    simpa only [Fintype.card_fin] using card_twoRest_add_two hpq
  let A := assembleRetained a (twoRest p q) b
  let N := G.neighbors (used A)
  have hNprob (hsize : (S ∪ twoRest p q).card + 1 = k) :
      Palette.IsProbabilityWeight (Palette.pushWeight (Subtype.val : N → X) (uniformWeight N)) := by
    have hcard : (1 - r) * Fintype.card X ≤ (N.card : ℝ) := hG _ (by
      simpa only [card_used, Fintype.card_coe] using hsize)
    have hNpos : 0 < N.card := by
      have hpos : (0 : ℝ) < (1 - r) * Fintype.card X :=
        mul_pos (sub_pos.mpr hr1) (Nat.cast_pos.mpr hnpos)
      exact_mod_cast hpos.trans_le hcard
    let instN : Nonempty N := nonempty_coe_sort.mpr (card_pos.mp hNpos)
    exact isProbabilityWeight_uniformWeight.pushWeight _
  by_cases hp : p ∈ S
  · have hq : q ∉ S := fun hq => hnot ⟨hp, hq⟩
    have hsize : (S ∪ twoRest p q).card + 1 = k := by
      rw [union_twoRest_of_one_fixed hp hq, card_insert_of_notMem (left_not_mem_twoRest p q)]
      omega
    let μ := pointWeight (a ⟨p, hp⟩)
    let ν := Palette.pushWeight (Subtype.val : N → X) (uniformWeight N)
    have hμ : Palette.IsProbabilityWeight μ := isProbabilityWeight_pointWeight _
    have hν : Palette.IsProbabilityWeight ν := hNprob hsize
    refine ⟨μ, ν, hμ, hν, WeightedChannel.MixingCoupling.constant hμ hν (3 * r) ?_, ?_, ?_⟩
    · intro x y hx hy
      have hx' : x = a ⟨p, hp⟩ := by
        by_contra h
        apply hx
        exact ite_eq_right h
      obtain ⟨z, rfl⟩ := WeightedChannel.exists_preimage_of_pushWeight_ne_zero
        (Subtype.val : N → X) (uniformWeight N) y hy
      have hz := mem_neighbors.mp z.property
      change insert z.val (used (assembleRetained a (twoRest p q) b)) ∈ G.edges at hz
      rw [used_assembleRetained_one_fixed a hp hq] at hz
      simpa only [pinnedCompletionRelation, hx', insert_comm] using hz
    · intro f _
      simp only [conditionalLaw, hp, dite_true, hq, ite_false, μ, add_zero, le_refl]
    · intro f hf
      rw [conditionalLaw, dite_eq_right hq, mean_pushWeight, ite_eq_left hp]
      exact (hG.punctured_neighbor_mean hr1 A hsize hnpos f hf).trans_eq (by
        dsimp only [ν]
        rw [mean_pushWeight]
        rfl)
  · by_cases hq : q ∈ S
    · have hsize : (S ∪ twoRest p q).card + 1 = k := by
        have hswap : twoRest q p = twoRest p q := by ext j; simp only [mem_twoRest, and_comm]
        rw [← hswap, union_twoRest_of_one_fixed hq hp,
          card_insert_of_notMem (left_not_mem_twoRest q p), hswap]
        omega
      let μ := Palette.pushWeight (Subtype.val : N → X) (uniformWeight N)
      let ν := pointWeight (a ⟨q, hq⟩)
      have hμ : Palette.IsProbabilityWeight μ := hNprob hsize
      have hν : Palette.IsProbabilityWeight ν := isProbabilityWeight_pointWeight _
      refine ⟨μ, ν, hμ, hν, WeightedChannel.MixingCoupling.constant hμ hν (3 * r) ?_, ?_, ?_⟩
      · intro x y hx hy
        have hy' : y = a ⟨q, hq⟩ := by
          by_contra h
          apply hy
          exact ite_eq_right h
        obtain ⟨z, rfl⟩ := WeightedChannel.exists_preimage_of_pushWeight_ne_zero
          (Subtype.val : N → X) (uniformWeight N) x hx
        have hz := mem_neighbors.mp z.property
        have he : used (assembleRetained a (twoRest p q) b) =
            insert (a ⟨q, hq⟩) (used (retainedValues a (twoRest p q) b)) := by
          have hswap : twoRest p q = twoRest q p := by ext j; simp only [mem_twoRest, and_comm]
          have haux : ∀ c : Fin (retainedCount S (twoRest p q)) ↪ FreeVal a,
              used (assembleRetained a (twoRest p q) c) =
                insert (a ⟨q, hq⟩) (used (retainedValues a (twoRest p q) c)) := by
            rw [hswap]
            intro c
            exact used_assembleRetained_one_fixed a hq hp c
          exact haux b
        change insert z.val (used (assembleRetained a (twoRest p q) b)) ∈ G.edges at hz
        rw [he] at hz
        simpa only [pinnedCompletionRelation, hy'] using hz
      · intro f hf
        rw [conditionalLaw, dite_eq_right hp, mean_pushWeight, ite_eq_left hq]
        exact (hG.punctured_neighbor_mean hr1 A hsize hnpos f hf).trans_eq (by
          dsimp only [μ]
          rw [mean_pushWeight]
          rfl)
      · intro f _
        simp only [conditionalLaw, hq, dite_true, hp, ite_false, ν, add_zero, le_refl]
    · have hsize : (S ∪ twoRest p q).card + 2 = k := by
        rw [union_twoRest_of_free hp hq]
        exact hrest
      let instFree : Nonempty (FreeVal A) := Fintype.card_pos_iff.mp (by
        rw [card_freeVal]
        omega)
      let e : FreeVal A ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
      let μ := Palette.pushWeight e (uniformWeight (FreeVal A))
      have hμ : Palette.IsProbabilityWeight μ := isProbabilityWeight_uniformWeight.pushWeight e
      obtain ⟨K, hpos, hsupp, hstat, hbound⟩ := hG.exists_puncturedLink_kernel hr hr3 A hsize hn
      refine ⟨μ, μ, hμ, hμ, ?_, ?_, ?_⟩
      · apply WeightedChannel.MixingCoupling.of_embeddings e e
          isProbabilityWeight_uniformWeight isProbabilityWeight_uniformWeight K hpos hstat hbound
        intro x y hK
        have hrel : G.puncturedLink A y x := by
          by_contra h
          exact hK (hsupp y x h)
        change insert y.val (insert x.val (used (assembleRetained a (twoRest p q) b))) ∈ G.edges at hrel
        rw [used_assembleRetained_two_free a hp hq] at hrel
        simpa only [pinnedCompletionRelation, e, Function.Embedding.coeFn_mk, insert_comm] using hrel
      · intro f _
        simp only [conditionalLaw, hp, dite_false, hq, ite_false, add_zero]
        exact le_rfl
      · intro f _
        simp only [conditionalLaw, hq, dite_false, hp, ite_false, add_zero]
        exact le_rfl

end SingletonTransfer.KGraph
