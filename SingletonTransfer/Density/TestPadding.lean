module

public import SingletonTransfer.Hypergraph.Padding
public import SingletonTransfer.Density.Test

/-! # Padding an actual forbidden family preserves every coordinate-test density -/

@[expose] public section

namespace SingletonTransfer.TestDensity

open KGraph

universe u v

variable {k f : ℕ} {ι : Type u} {C : ι → Type v}
  [∀ i, Fintype (C i)]
  (F : ∀ i, KGraph k (C i)) (e : ∀ i, C i ↪ Fin f) (S : TestSystem k)

theorem realizable_pad_iff (d : ℝ) :
    realizable (fun i => (F i).pad (e i)) S d ↔ realizable F S d := by
  constructor
  · intro h η hη N
    obtain ⟨n, hn, G, hfree, hG⟩ := h η hη (max N f)
    have hnf : Fintype.card (Fin f) ≤ Fintype.card (Fin n) := by
      simpa using (le_max_right N f).trans hn
    refine ⟨n, (le_max_left N f).trans hn, G, ?_, hG⟩
    intro i hi
    exact hfree i ((nonempty_embedding_pad_iff (F i) G (e i) hnf).mpr hi)
  · intro h η hη N
    obtain ⟨n, hn, G, hfree, hG⟩ := h η hη N
    refine ⟨n, hn, G, ?_, hG⟩
    intro i hi
    obtain ⟨g⟩ := hi
    exact hfree i ⟨g.comp ((F i).padEmbedding (e i))⟩

theorem density_pad_eq : density (fun i => (F i).pad (e i)) S = density F S := by
  unfold density
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, admissible, realizable_pad_iff F e S d]

end SingletonTransfer.TestDensity
