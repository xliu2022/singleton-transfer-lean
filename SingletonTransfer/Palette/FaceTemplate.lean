module

public import SingletonTransfer.Palette.FaceFamily
public import SingletonTransfer.Palette.HomEnumeration
public import SingletonTransfer.Ramsey.DisjointBlocks

/-!
# The finite template for face-colouring realization

The template has one block for each palette colour, one for each allowed
tuple, and one for each specified colouring of each ordered forbidden graph.
All blocks have their full vertex sets and full face assignments.
-/

@[expose] public section

namespace SingletonTransfer.Palette.FaceTemplate

universe u v
variable {k : ℕ} {C : Type v}

/-- Prescribe a tuple on the vertex-deletion faces of its k-vertex block. -/
noncomputable def tupleColour (t : Fin k → C) (s : Face (k - 1) (Fin k)) : Option C := by
  classical
  exact if h : ∃ i : Fin k, KGraph.faceTuple Finset.univ (by simp) i = s
    then some (t h.choose) else none

theorem tupleColour_face (t : Fin k → C) (i : Fin k) :
    tupleColour t (KGraph.faceTuple Finset.univ (by simp) i) = some (t i) := by
  classical
  let h : ∃ j : Fin k,
      KGraph.faceTuple (Finset.univ : Finset (Fin k)) (by simp) j =
      KGraph.faceTuple (Finset.univ : Finset (Fin k)) (by simp) i := ⟨i, rfl⟩
  rw [tupleColour, dite_eq_left h]
  exact congrArg (fun j => some (t j))
    (KGraph.faceTuple_injective Finset.univ (by simp) h.choose_spec)

variable {J : Type u} {n : J → ℕ}
  [Fintype J] [Fintype C] [DecidableEq C]

/-- A finite catalogue of all required template blocks. -/
abbrev Index (G : ∀ j, KGraph k (Fin (n j))) (P : Palette k C) :=
  C ⊕ ({t : Fin k → C // t ∈ P.tuples} ⊕
    Σ j, KGraph.FaceColouring (G j) P)

def size (G : ∀ j, KGraph k (Fin (n j))) (P : Palette k C) : Index G P → ℕ
  | Sum.inl _ => k - 1
  | Sum.inr (Sum.inl _) => k
  | Sum.inr (Sum.inr j) => n j.1

noncomputable def blockColour (G : ∀ j, KGraph k (Fin (n j))) (P : Palette k C) :
    ∀ j : Index G P, Face (k - 1) (Fin (size G P j)) → Option C
  | Sum.inl c => fun _ => some c
  | Sum.inr (Sum.inl t) => tupleColour t.val
  | Sum.inr (Sum.inr j) => fun s => some (j.2 s)

/-- A single finite ordered partial colouring contains every required block. -/
theorem exists_template (G : ∀ j, KGraph k (Fin (n j))) (P : Palette k C)
    (hk : 2 ≤ k) :
    ∃ b : ℕ, ∃ B : Face (k - 1) (Fin b) → Option C,
      (∀ c : C, ∃ e : Fin (k - 1) ↪o Fin b,
        ∀ s, B (Face.map e.toEmbedding s) = some c) ∧
      (∀ t ∈ P.tuples, ∃ e : Fin k ↪o Fin b,
        ∀ i, B (Face.map e.toEmbedding
          (KGraph.faceTuple Finset.univ (by simp) i)) = some (t i)) ∧
      (∀ j (χ : KGraph.FaceColouring (G j) P), ∃ e : Fin (n j) ↪o Fin b,
        ∀ s, B (Face.map e.toEmbedding s) = some (χ s)) := by
  classical
  obtain ⟨b, B, hB⟩ := Ramsey.exists_disjoint_blocks
    (k - 1) (by omega) (size G P) (blockColour G P)
  refine ⟨b, B, ?_, ?_, ?_⟩
  · intro c
    exact hB (Sum.inl c)
  · intro t ht
    obtain ⟨e, he⟩ := hB (Sum.inr (Sum.inl ⟨t, ht⟩))
    refine ⟨e, ?_⟩
    intro i
    exact (he _).trans (tupleColour_face t i)
  · intro j χ
    exact hB (Sum.inr (Sum.inr ⟨j, χ⟩))

end SingletonTransfer.Palette.FaceTemplate

