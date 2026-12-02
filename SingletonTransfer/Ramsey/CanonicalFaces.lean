module

public import SingletonTransfer.Ramsey.FaceRamsey

/-!
# Canonical labels on all colored faces

Iterating the one-color ordered face Ramsey theorem over the original
colors gives a copy in which the new label of a colored face depends only
on its original color. The complete partial coloring is preserved.
-/

@[expose] public section

namespace SingletonTransfer.Ramsey

universe u v

variable {d b : ℕ} {C : Type u} [DecidableEq C]
variable (B : Face d (Fin b) → Option C)
variable (κ : Type v) [Fintype κ] [Nonempty κ]

/-- Canonicalize a specified finite collection of original face colors. -/
theorem exists_canonical_faces_on (T : Finset C) :
    ∃ n : ℕ, ∃ D : Face d (Fin n) → Option C,
      ∀ χ : Face d (Fin n) → κ,
        ∃ f : Fin b ↪o Fin n,
          (∀ s, D (Face.map f.toEmbedding s) = B s) ∧
          ∀ c ∈ T, ∃ a : κ, ∀ s,
            B s = some c → χ (Face.map f.toEmbedding s) = a := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨b, B, ?_⟩
    intro χ
    refine ⟨(OrderIso.refl (Fin b)).toOrderEmbedding, ?_, ?_⟩
    · intro s
      change B (Face.map (Function.Embedding.refl _) s) = B s
      rw [Face.map_refl]
    · simp
  | @insert c T hcT ih =>
    obtain ⟨n, D, hD⟩ := ih
    obtain ⟨m, E, hE⟩ := exists_ordered_face_ramsey D c κ
    refine ⟨m, E, ?_⟩
    intro χ
    obtain ⟨g, hg, a, ha⟩ := hE χ
    obtain ⟨f, hf, hcanon⟩ := hD (fun s => χ (Face.map g.toEmbedding s))
    have hcomp (s : Face d (Fin b)) :
        Face.map (f.trans g).toEmbedding s =
          Face.map g.toEmbedding (Face.map f.toEmbedding s) :=
      (Face.map_comp f.toEmbedding g.toEmbedding s).symm
    refine ⟨f.trans g, ?_, ?_⟩
    · intro s
      rw [hcomp, hg, hf]
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | htT
      · refine ⟨a, ?_⟩
        intro s hs
        rw [hcomp]
        exact ha (Face.map f.toEmbedding s) ((hf s).trans hs)
      · obtain ⟨a', ha'⟩ := hcanon t htT
        refine ⟨a', ?_⟩
        intro s hs
        rw [hcomp]
        exact ha' s hs

/-- A finite ordered Ramsey extension in which every new face label is a
function of its original color. Empty original color types are included. -/
theorem exists_canonical_faces [Fintype C] :
    ∃ n : ℕ, ∃ D : Face d (Fin n) → Option C,
      ∀ χ : Face d (Fin n) → κ,
        ∃ f : Fin b ↪o Fin n,
          (∀ s, D (Face.map f.toEmbedding s) = B s) ∧
          ∃ ρ : C → κ, ∀ s c,
            B s = some c → χ (Face.map f.toEmbedding s) = ρ c := by
  classical
  obtain ⟨n, D, hD⟩ := exists_canonical_faces_on B κ Finset.univ
  refine ⟨n, D, ?_⟩
  intro χ
  obtain ⟨f, hf, hcanon⟩ := hD χ
  choose ρ hρ using fun c => hcanon c (Finset.mem_univ c)
  exact ⟨f, hf, ρ, fun s c hs => hρ c s hs⟩

end SingletonTransfer.Ramsey
