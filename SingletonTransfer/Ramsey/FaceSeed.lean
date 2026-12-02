module

public import SingletonTransfer.Ramsey.FaceSeedBasic
public import SingletonTransfer.Ramsey.FaceStructures

/-! The disjoint seed as an actual partite structure. -/

@[expose] public section

namespace SingletonTransfer.Partite

universe u
variable {b N d : ℕ} {C : Type u}

noncomputable def seedStructure (B : Face d (Fin b) → Option C) :
    Structure d (Fin N) (SeedVertex b N) C :=
  ofFaceColouring (seedColour (N := N) B)

theorem seedStructure_copy (hd : 0 < d) (B : Face d (Fin b) → Option C)
    (p : Fin b ↪o Fin N) (s : Face d (Fin b)) :
    toFaceColouring (seedStructure (N := N) B) (Face.map (seedCopy p) s) = B s := by
  rw [seedStructure, toFaceColouring_ofFaceColouring_of_projection
    (seedColour (N := N) B) (seedCopy p) p.toEmbedding (fun _ => rfl) s]
  exact seedColour_copy hd B p s

end SingletonTransfer.Partite
