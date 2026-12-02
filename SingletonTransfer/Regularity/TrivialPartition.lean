module

public import SingletonTransfer.Regularity.FaceRefinement

/-!
# The initial one-class partition on every face

Nonempty clusters provide an actual assignment on every face. Giving all
assignments the same label supplies a genuine initial face partition, from
which bounded relative-regularity constructions can start.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

universe u v

variable (k : ℕ) (I : Type u) [LinearOrder I] (V : I → Type v)
  [∀ i, Nonempty (V i)]

/-- Every actual face assignment starts in a single nonempty cell. -/
def trivial : FacePartition k I V where
  size := fun _ => 1
  size_pos := fun _ => Nat.one_pos
  label := fun _ _ => 0
  label_surjective := by
    intro X c
    refine ⟨fun i => Classical.choice (inferInstance : Nonempty (V i.val)), ?_⟩
    exact (Fin.eq_zero c).symm

@[simp] theorem trivial_size (X : Face (k - 1) I) :
    (trivial k I V).size X = 1 := rfl

@[simp] theorem trivial_label (X : Face (k - 1) I) (a : LocalVertices V X.val) :
    (trivial k I V).label X a = ⟨0, (trivial k I V).size_pos X⟩ := rfl

/-- Every face partition refines the initial one-class partition. -/
theorem refines_trivial (P : FacePartition k I V) : P.Refines (trivial k I V) := by
  intro X a b _
  rfl

@[simp] theorem trivial_profile_card (e : Face k I) :
    Fintype.card ((trivial k I V).Profile e) = 1 := by
  rw [profile_card]
  simp [trivial]

end SingletonTransfer.Regularity.FacePartition
