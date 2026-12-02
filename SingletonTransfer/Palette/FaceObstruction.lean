module

public import SingletonTransfer.Palette.FaceFamily
public import SingletonTransfer.Palette.RootLabelling

/-!
# A face-root obstruction has a tuple and a colour

An edgeless palette maps to the one-colour empty palette, which is deficient
when every input graph has an edge. Thus an obstruction to all root-class
targets has an actual tuple. Positive arity then supplies a colour with which
to complete a partial face colouring.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w

variable {k q : ℕ} {ι : Type u} {C : ι → Type v} {V : Type w}
  [∀ i, Fintype (C i)]

/-- An actual tuple is forced by obstruction to all finite root-class
targets. The source colour type need not be finite or nonempty. -/
theorem tuples_nonempty_of_face_root_obstruction
    (F : ∀ i, KGraph k (C i)) (P : Palette k V)
    (hF : ∀ i, (F i).edges.Nonempty)
    (hP : ∀ T : FinitePalette k,
      RootClass (FaceFamily.palette F) q T.palette → ¬ Nonempty (Hom P T.palette)) :
    P.tuples.Nonempty := by
  classical
  by_contra h
  have hempty : P.tuples = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  let T : FinitePalette k := ⟨1, empty k (Fin 1)⟩
  have hT : RootClass (FaceFamily.palette F) q T.palette :=
    (deficient_empty (FaceFamily.palette F) (FaceFamily.palette_tuples_nonempty F hF)).rootClass q
  let f : Hom P T.palette :=
    { toFun := fun _ => 0
      map_tuple := by
        intro t ht
        simp [hempty] at ht }
  exact hP T hT ⟨f⟩

/-- Positive arity provides a default colour for completing the compiler's
partial colouring; no nonempty-colour hypothesis is added to its input. -/
theorem nonempty_colors_of_face_root_obstruction
    (F : ∀ i, KGraph k (C i)) (P : Palette k V)
    (hk : 0 < k) (hF : ∀ i, (F i).edges.Nonempty)
    (hP : ∀ T : FinitePalette k,
      RootClass (FaceFamily.palette F) q T.palette → ¬ Nonempty (Hom P T.palette)) :
    Nonempty V := by
  obtain ⟨t, _⟩ := tuples_nonempty_of_face_root_obstruction F P hF hP
  exact ⟨t ⟨0, hk⟩⟩

end SingletonTransfer.Palette
