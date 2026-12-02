module

public import SingletonTransfer.Reduced.Contraction

/-! Three genuine transversals inhabited on every constituent of a
prescribed number of indices. The class contraction and finite Ramsey
theorem have already been proved, so the bound precedes all class sizes. -/

@[expose] public section

namespace SingletonTransfer.ReducedGraph

universe u
variable {I : Type u} [LinearOrder I]

abbrev FaceSection (R : ReducedGraph 3 I) := ∀ X, Fin (R.size X)

def InhabitedTransversals {t : ℕ} (R : ReducedGraph 3 I)
    (f : Fin t ↪o I) (σ : Fin 3 → R.FaceSection) : Prop :=
  ∀ e : Face 3 (Fin t),
    (fun i => σ i (KGraph.faceTuple (Face.map f.toEmbedding e).val
      (Face.map f.toEmbedding e).property i)) ∈ R.tuples (Face.map f.toEmbedding e)

theorem exists_inhabited_transversals (t : ℕ) (ht : 3 ≤ t)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ R : ReducedGraph 3 (Fin n),
      R.UniformDense μ →
      ∃ f : Fin t ↪o Fin n, ∃ σ : Fin 3 → R.FaceSection,
        R.InhabitedTransversals f σ := by
  classical
  obtain ⟨s,hs,hcontract⟩ := exists_contraction (by decide : 3 ≤ 3) (half_pos hμ)
  obtain ⟨m₀,hmono⟩ := ReducedConstituents.exists_homogeneous_dense 3 t s ht hs
  let m := max 3 m₀
  obtain ⟨N,hN⟩ := hcontract m (Nat.le_max_left _ _)
  refine ⟨N,?_⟩
  intro n hn R hR
  obtain ⟨f,S,hS⟩ := hN n hn R μ hR
  obtain ⟨g,P,hP,hden,_⟩ := hmono m (Nat.le_max_right _ _)
    (fun e => R.sampledConstituents S (Face.map f.toEmbedding e)) (μ-μ/2) hS
  have hpos : 0 < ReducedConstituents.uniformValue P := by linarith only [hμ,hden]
  have htuple : P.tuples.Nonempty := by
    by_contra hempty
    have hz : P.tuples = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    simp only [ReducedConstituents.uniformValue,hz,Finset.card_empty,Nat.cast_zero,
      zero_div,lt_self_iff_false] at hpos
  obtain ⟨a,ha⟩ := htuple
  refine ⟨g.trans f,fun i X => S X (a i),?_⟩
  intro e
  have hmem : a ∈ (R.sampledConstituents S
      (Face.map f.toEmbedding (Face.map g.toEmbedding e))).tuples := by
    rw [hP e]
    exact ha
  have hactual := (mem_sampledConstituents R S _ a).mp hmem
  have hmap : g.toEmbedding.trans f.toEmbedding = (g.trans f).toEmbedding := by
    rfl
  have he := Face.map_comp g.toEmbedding f.toEmbedding e
  rw [hmap] at he
  rw [he] at hactual
  exact hactual

end SingletonTransfer.ReducedGraph
