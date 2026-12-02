module

public import SingletonTransfer.Hypergraph.OneFreeCoordinate
public import SingletonTransfer.Density.Test
public import Mathlib.Data.Finset.Sigma

/-! # Actual coface degrees in arbitrary uniformity -/

@[expose] public section

namespace SingletonTransfer.KGraph

open TestSystem
open scoped BigOperators

universe u

variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def neighbors (G : KGraph k V) (e : Finset V) : Finset V :=
  Finset.univ.filter fun v => insert v e ∈ G.edges

def codegree (G : KGraph k V) (e : Finset V) : ℕ := (G.neighbors e).card

def HasMinCodegree (G : KGraph k V) (d : ℝ) : Prop :=
  ∀ e : Finset V, e.card + 1 = k → d ≤ G.codegree e

@[simp] theorem mem_neighbors {G : KGraph k V} {e : Finset V} {v : V} :
    v ∈ G.neighbors e ↔ insert v e ∈ G.edges := by simp [neighbors]

theorem HasMinCodegree.mono {G : KGraph k V} {d d' : ℝ}
    (hG : G.HasMinCodegree d) (hd : d' ≤ d) : G.HasMinCodegree d' :=
  fun e he => hd.trans (hG e he)

theorem neighbor_not_mem {G : KGraph k V} {e : Finset V} (he : e.card + 1 = k)
    {v : V} (hv : v ∈ G.neighbors e) : v ∉ e := by
  intro hve
  have hcard := G.uniform _ (mem_neighbors.mp hv)
  rw [Finset.insert_eq_of_mem hve] at hcard
  omega

def prefixEdge (f : Fin k) (x : OtherPositions f → V) : Finset V := Finset.univ.image x

def completions (G : KGraph k V) (f : Fin k) (x : OtherPositions f → V) : Finset V :=
  Finset.univ.filter fun v => completeTuple f x v ∈ G.toPalette.tuples

omit [Fintype V] in
theorem tupleEdge_completeTuple (f : Fin k) (x : OtherPositions f → V) (v : V) :
    tupleEdge (completeTuple f x v) = insert v (prefixEdge f x) := by
  ext w
  simp only [mem_tupleEdge, Finset.mem_insert, prefixEdge, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hif : i = f
    · subst i
      exact Or.inl (by simpa using hi.symm)
    · exact Or.inr ⟨⟨i, hif⟩, by simpa [completeTuple, hif] using hi⟩
  · rintro (rfl | ⟨i, hi⟩)
    · exact ⟨f, by simp⟩
    · exact ⟨i.val, (completeTuple_other f x v i).trans hi⟩

omit [Fintype V] in
theorem card_prefixEdge (f : Fin k) (x : OtherPositions f → V) (hx : Function.Injective x) :
    (prefixEdge f x).card = k - 1 := by
  rw [prefixEdge, Finset.card_image_of_injective _ hx, Finset.card_univ, card_otherPositions]

theorem completions_eq_neighbors (G : KGraph k V) (f : Fin k) (x : OtherPositions f → V) :
    G.completions f x = G.neighbors (prefixEdge f x) := by
  ext v
  simp only [completions, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_toPalette, tupleEdge_completeTuple, mem_neighbors]

theorem completions_card_le (G : KGraph k V) (f : Fin k) (x : OtherPositions f → V) :
    (G.completions f x).card ≤ Fintype.card V := Finset.card_le_univ _

theorem injective_of_mem_completions {G : KGraph k V} {f : Fin k}
    {x : OtherPositions f → V} {v : V} (hv : v ∈ G.completions f x) :
    Function.Injective x := by
  have hx := G.toPalette_rainbow _ (Finset.mem_filter.mp hv).2
  intro i j hij
  apply Subtype.ext
  apply hx
  simpa using hij

/-- Every tested ordered edge is counted once by its tested prefix and its
actual free-coordinate completion. -/
theorem edgeCount_eq_sum_completions (G : KGraph k V) {S : TestSystem k}
    (Q : Relations S V) (f : Fin k) (hf : Avoids S f) :
    edgeCount G S Q = ∑ x ∈ prefixDomain S Q f hf, (G.completions f x).card := by
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun x _ =>
    (⟨fun i : OtherPositions f => x i.val, x f⟩ : Σ _ : OtherPositions f → V, V))
  · intro x hx
    obtain ⟨hxd, hxe⟩ := Finset.mem_filter.mp hx
    rw [domain_eq_cylinder Q f hf] at hxd
    apply Finset.mem_sigma.mpr
    refine ⟨(mem_cylinder.mp hxd).2, ?_⟩
    simpa only [completions, Finset.mem_filter, Finset.mem_univ, true_and,
      completeTuple_restrict] using hxe
  · intro x _ y _ h
    have hp := congrArg Sigma.fst h
    have hf' := congrArg (fun p : Σ _ : OtherPositions f → V, V => p.2) h
    funext i
    by_cases hi : i = f
    · simpa [hi] using hf'
    · exact congrFun hp ⟨i, hi⟩
  · intro p hp
    obtain ⟨hpd, hpe⟩ := Finset.mem_sigma.mp hp
    refine ⟨completeTuple f p.1 p.2, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [domain_eq_cylinder Q f hf]
      simpa using hpd
    · exact (Finset.mem_filter.mp hpe).2
    · apply Sigma.ext
      · funext i
        simp
      · exact heq_of_eq (completeTuple_free f p.1 p.2)

end SingletonTransfer.KGraph
