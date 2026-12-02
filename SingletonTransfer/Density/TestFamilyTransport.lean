module

public import SingletonTransfer.Density.Test

/-! # Exact forbidden-family reindexing and source relabelling -/

@[expose] public section

namespace SingletonTransfer.TestDensity

open KGraph

universe u v w z

variable {k : ℕ} {ι : Type u} {C : ι → Type v}

theorem realizable_reindex_iff (F : ∀ i, KGraph k (C i)) {J : Type w}
    (e : J → ι) (he : Function.Surjective e) (S : TestSystem k) (d : ℝ) :
    realizable (fun j => F (e j)) S d ↔ realizable F S d := by
  constructor
  · intro h η hη N
    obtain ⟨m, hm, G, hfree, hG⟩ := h η hη N
    refine ⟨m, hm, G, ?_, hG⟩
    intro i hi
    obtain ⟨j, rfl⟩ := he i
    exact hfree j hi
  · intro h η hη N
    obtain ⟨m, hm, G, hfree, hG⟩ := h η hη N
    exact ⟨m, hm, G, fun j => hfree (e j), hG⟩

theorem density_reindex_eq (F : ∀ i, KGraph k (C i)) {J : Type w}
    (e : J → ι) (he : Function.Surjective e) (S : TestSystem k) :
    density (fun j => F (e j)) S = density F S := by
  unfold density
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, admissible, realizable_reindex_iff F e he S d]

theorem realizable_relabel_source_iff (F : ∀ i, KGraph k (C i))
    {D : ι → Type z} [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (D i)]
    (e : ∀ i, C i ≃ D i) (S : TestSystem k) (d : ℝ) :
    realizable (fun i => (F i).relabel (e i)) S d ↔ realizable F S d := by
  constructor
  · intro h η hη N
    obtain ⟨m, hm, G, hfree, hG⟩ := h η hη N
    refine ⟨m, hm, G, ?_, hG⟩
    rintro i ⟨g⟩
    exact hfree i ⟨g.comp ((F i).relabelInverseEmbedding (e i))⟩
  · intro h η hη N
    obtain ⟨m, hm, G, hfree, hG⟩ := h η hη N
    refine ⟨m, hm, G, ?_, hG⟩
    rintro i ⟨g⟩
    exact hfree i ⟨g.comp ((F i).relabelEmbedding (e i))⟩

theorem density_relabel_source_eq (F : ∀ i, KGraph k (C i))
    {D : ι → Type z} [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (D i)]
    (e : ∀ i, C i ≃ D i) (S : TestSystem k) :
    density (fun i => (F i).relabel (e i)) S = density F S := by
  unfold density
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, admissible, realizable_relabel_source_iff F e S d]

end SingletonTransfer.TestDensity
