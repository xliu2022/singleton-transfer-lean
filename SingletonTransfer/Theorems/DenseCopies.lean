module

public import SingletonTransfer.Hypergraph.CloneDensity
public import SingletonTransfer.Weighted.DenseSamples

/-!
# Many copies of a dense small hypergraph

Uniform independent sampling first gives many dense clones. Discarding the
colliding samples leaves injective maps, and grouping them by their actual
clone graph supplies one dense finite graph with many embeddings.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

open scoped BigOperators
open Palette WeightedKernel

universe u v
variable {k : ℕ} {V : Type u} {W : Type v}

section Functions

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The actual finite set of injective edge-preserving vertex functions. -/
def embeddingFunctions (F : KGraph k V) (G : KGraph k W) : Finset (V → W) :=
  Finset.univ.filter fun f => Function.Injective f ∧
    ∀ e ∈ F.edges, e.image f ∈ G.edges

@[simp] theorem mem_embeddingFunctions {F : KGraph k V} {G : KGraph k W}
    {f : V → W} : f ∈ embeddingFunctions F G ↔
      Function.Injective f ∧ ∀ e ∈ F.edges, e.image f ∈ G.edges := by
  simp [embeddingFunctions]

/-- Membership supplies an embedding with exactly the specified function. -/
def embeddingOfMem {F : KGraph k V} {G : KGraph k W} {f : V → W}
    (hf : f ∈ embeddingFunctions F G) : Embedding F G where
  toFun := f
  map_edge := (mem_embeddingFunctions.mp hf).2
  injective := (mem_embeddingFunctions.mp hf).1

@[simp] theorem embeddingOfMem_apply {F : KGraph k V} {G : KGraph k W}
    {f : V → W} (hf : f ∈ embeddingFunctions F G) (x : V) :
    embeddingOfMem hf x = f x := rfl

theorem Embedding.mem_embeddingFunctions {F : KGraph k V} {G : KGraph k W}
    (f : Embedding F G) : (fun x => f x) ∈ embeddingFunctions F G :=
  KGraph.mem_embeddingFunctions.mpr ⟨f.injective, f.map_edge⟩

end Functions

/-- A density surplus and a controlled collision probability produce a
dense `m`-vertex graph with more than a fixed proportion of all vertex maps
as actual embeddings. The cardinality factor counts every `m`-vertex graph. -/
theorem exists_dense_many_embeddings {m n : ℕ} (G : KGraph k (Fin n))
    {a ε : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hm : 0 < m) (hn : 0 < n)
    (hgap : a + 2 * ε < G.uniformValue - (k.choose 2 : ℝ) / (m : ℝ))
    (hcollision : (m.choose 2 : ℝ) / (n : ℝ) ≤ ε) :
    ∃ J : KGraph k (Fin m), a < J.uniformValue ∧
      (ε / (Fintype.card (KGraph k (Fin m)) : ℝ)) * (n : ℝ) ^ m <
        ((embeddingFunctions J G).card : ℝ) := by
  classical
  let μ := piWeight (fun _ : Fin m => uniformFinWeight n)
  have hμ : IsProbabilityWeight μ :=
    isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformFinWeight hn)
  let S := Finset.univ.filter fun x : Fin m → Fin n =>
    Function.Injective x ∧ a < (G.clone x).uniformValue
  let B := Finset.univ.filter fun x : Fin m → Fin n => ¬ Function.Injective x
  have hmean : a + 2 * ε < mean μ (fun x => (G.clone x).uniformValue) := by
    have hloss := weightedValue_sub_choose_div_le_mean_clone G
      (isProbabilityWeight_uniformFinWeight hn) hm
    have hu : weightedValue G.toPalette (uniformFinWeight n) = G.uniformValue := by
      rw [uniformValue, Fintype.card_fin]
      rfl
    rw [hu] at hloss
    exact hgap.trans_le hloss
  have hB : mass μ B ≤ ε := (mass_noninjective_uniform_samples_le m n hn).trans hcollision
  have hgood : ε < mass μ S := by
    have h := mass_superlevel_outside_bad_gt hμ ha
      (fun x : Fin m → Fin n => (G.clone x).uniformValue_le_one (by simpa using hm))
      B hmean hB
    simpa only [S, B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using h
  let : Nonempty (KGraph k (Fin m)) := ⟨empty k (Fin m)⟩
  obtain ⟨J, hJmass⟩ := exists_fiber_mass_gt μ S (fun x => G.clone x) hgood
  have hKpos : (0 : ℝ) < Fintype.card (KGraph k (Fin m)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hJpos : 0 < mass μ (S.filter fun x => G.clone x = J) := by
    exact (div_pos hε hKpos).trans (by simpa using hJmass)
  obtain ⟨x, hx, _hxpos⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun x _ => hμ.1 x)).mp hJpos
  have hxS := (Finset.mem_filter.mp hx).1
  have hxJ := (Finset.mem_filter.mp hx).2
  have hJdense : a < J.uniformValue := by
    rw [← hxJ]
    exact (Finset.mem_filter.mp hxS).2.2
  have hsub : (S.filter fun x => G.clone x = J) ⊆ embeddingFunctions J G := by
    intro y hy
    obtain ⟨hyS, hyJ⟩ := Finset.mem_filter.mp hy
    apply mem_embeddingFunctions.mpr
    refine ⟨(Finset.mem_filter.mp hyS).2.1, ?_⟩
    intro e he
    have hclone : e ∈ (G.clone y).edges := by simpa only [hyJ] using he
    exact (mem_clone.mp hclone).2
  refine ⟨J, hJdense, ?_⟩
  have hJcount : ε / (Fintype.card (KGraph k (Fin m)) : ℝ) <
      ((S.filter fun x => G.clone x = J).card : ℝ) / (n : ℝ) ^ m := by
    simpa only [μ, mass_uniform_samples] using hJmass
  have hcount := (lt_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn) m)).mp hJcount
  exact hcount.trans_le (Nat.cast_le.mpr (Finset.card_le_card hsub))

end SingletonTransfer.KGraph
