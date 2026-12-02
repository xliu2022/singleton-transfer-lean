module

public import SingletonTransfer.Transforms.RootBalance
public import SingletonTransfer.Hypergraph.Uniform
public import SingletonTransfer.Palette.Weight

/-!
# Ordered masses of distinct root colors

The ordered injection sum is a factorial times the elementary symmetric sum.
This connects the actual root-tuple count to root-weight balancing.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace SingletonTransfer

namespace KGraph

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The palette polynomial is the usual hypergraph polynomial, multiplied by
 the number of orderings of an edge. -/
theorem weightedValue_toPalette (G : KGraph k V) (w : V → ℝ) :
    Palette.weightedValue G.toPalette w =
      (k.factorial : ℝ) * ∑ e ∈ G.edges, ∏ v ∈ e, w v := by
  unfold Palette.weightedValue
  rw [← Finset.sum_coe_sort]
  calc
    _ = ∑ z : (Σ e : G.edges, (Fin k ≃ (e.val : Finset V))),
        ∏ i, w ((z.2 i).val) := by
      exact (G.tupleEquiv.symm.sum_comp
        (fun t : G.toPalette.tuples => ∏ i, w (t.val i))).symm
    _ = ∑ e : G.edges, (k.factorial : ℝ) * ∏ v ∈ e.val, w v := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro e he
      have hp (σ : Fin k ≃ (e.val : Finset V)) :
          (∏ i, w ((σ i).val)) = ∏ v ∈ e.val, w v := by
        exact (σ.prod_comp (fun v => w v.val)).trans (Finset.prod_coe_sort e.val w)
      simp_rw [hp]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc : Fintype.card (Fin k ≃ (e.val : Finset V)) = k.factorial := by
        simpa using Fintype.card_equiv (Finset.equivFinOfCardEq (G.uniform _ e.property)).symm
      rw [hc]
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (fun x : ℝ => (k.factorial : ℝ) * x)
        (Finset.sum_coe_sort G.edges (fun e => ∏ v ∈ e, w v))

end KGraph

namespace Palette

/-- The mass of all ordered j-tuples of pairwise different root colors. -/
def distinctMass (q j : ℕ) (b : Fin q → ℝ) : ℝ :=
  ∑ f : Fin j ↪ Fin q, ∏ i, b (f i)

/-- The injection mass depends on the set of positions only through its size. -/
theorem sum_embedding_prod (I : Type*) [Fintype I] (q : ℕ) (b : Fin q → ℝ) :
    (∑ f : I ↪ Fin q, ∏ i, b (f i)) = distinctMass q (Fintype.card I) b := by
  let e : (I ↪ Fin q) ≃ (Fin (Fintype.card I) ↪ Fin q) :=
    Equiv.embeddingCongr (Fintype.equivFin I) (Equiv.refl _)
  unfold distinctMass
  calc
    _ = ∑ f : I ↪ Fin q, ∏ i, b ((e f) i) := by
      apply Finset.sum_congr rfl
      intro f hf
      exact ((Fintype.equivFin I).symm.prod_comp (fun i => b (f i))).symm
    _ = _ := e.sum_comp (fun f : Fin (Fintype.card I) ↪ Fin q => ∏ i, b (f i))

/-- Forgetting the order of an injective tuple gives the elementary symmetric
sum, with j! orderings for each set of j roots. -/
theorem distinctMass_eq_factorial_elementary (q j : ℕ) (b : Fin q → ℝ) :
    distinctMass q j b = (j.factorial : ℝ) * RootBalance.elementary Finset.univ j b := by
  let G : KGraph j (Fin q) :=
    ⟨Finset.univ.powersetCard j, fun e he => (Finset.mem_powersetCard.mp he).2⟩
  have hm (t : Fin j → Fin q) : t ∈ G.toPalette.tuples ↔ Function.Injective t := by
    rw [KGraph.mem_toPalette]
    change KGraph.tupleEdge t ∈ Finset.univ.powersetCard j ↔ _
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨KGraph.injective_of_tupleEdge_card, KGraph.tupleEdge_card t⟩
  let e : (Fin j ↪ Fin q) ≃ G.toPalette.tuples :=
    { toFun := fun f => ⟨f, (hm f).mpr f.injective⟩
      invFun := fun t => ⟨t.val, (hm t.val).mp t.property⟩
      left_inv := fun f => by rfl
      right_inv := fun t => by rfl }
  have he : distinctMass q j b = weightedValue G.toPalette b := by
    exact (e.sum_comp (fun t : G.toPalette.tuples => ∏ i, b (t.val i))).trans
      (Finset.sum_coe_sort G.toPalette.tuples (fun t => ∏ i, b (t i)))
  rw [he, KGraph.weightedValue_toPalette]
  rfl

/-- Equal root weights maximize every distinct-root mass. -/
theorem distinctMass_le_uniform (q j : ℕ) (hq : 0 < q) (b : Fin q → ℝ)
    (hb : ∀ i, 0 ≤ b i) :
    distinctMass q j b ≤ (Nat.descFactorial q j : ℝ) *
      ((∑ i, b i) / (q : ℝ)) ^ j := by
  rw [distinctMass_eq_factorial_elementary, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (RootBalance.elementary_le_uniform q j hq b hb)
    (Nat.cast_nonneg _)

@[simp] theorem distinctMass_const (q j : ℕ) (c : ℝ) :
    distinctMass q j (fun _ => c) = (Nat.descFactorial q j : ℝ) * c ^ j := by
  simp [distinctMass, Fintype.card_embedding_eq]

end Palette
end SingletonTransfer
