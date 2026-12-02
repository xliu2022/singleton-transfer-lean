module

public import SingletonTransfer.Hypergraph.RootFaceLabels
public import SingletonTransfer.Palette.FaceFamily

/-!
# A root-face dichotomy excludes every root-class colouring

This is the final exclusion step of the face compiler. Its hypotheses concern
only unordered faces and actual copies. A hypothetical colouring in any vertex
order pulls the target's root labels back to those faces. The repeated-root
alternative contradicts the target relation; an all-star copy contradicts the
deficiency of the target's deleted data palette.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w z

variable {k q : ℕ} {ι : Type u} {C : ι → Type v} {V : Type w} {D : Type z}
  [∀ i, Fintype (C i)]

/-- The unordered label dichotomy rules out a colouring by every palette in
the root-deletion class, for the currently chosen host vertex order. -/
theorem not_faceColouring_of_rootFace_dichotomy [LinearOrder V]
    [Fintype D] [DecidableEq D]
    (F : ∀ i, KGraph k (C i)) (H : KGraph k V)
    (hk : 0 < k) (hF : ∀ i, (F i).edges.Nonempty)
    (hlabels : ∀ ρ : Face (k - 1) V → Option (Fin q),
      RepeatedRoot H ρ ∨ ∃ i, AllStarCopy (F i) H ρ)
    {T : Palette k D} (hT : Palette.RootClass (Palette.FaceFamily.palette F) q T) :
    ¬ Nonempty (FaceColouring H T) := by
  rintro ⟨χ⟩
  obtain ⟨R, hR, hnr, hD⟩ := hT
  let e : R ↪ Fin q := Palette.rootLabel R hR
  let ρ : Face (k - 1) V → Option (Fin q) := Palette.rootLabelsOfSet R e ∘ χ
  rcases hlabels ρ with hrepeated | ⟨i, hstar⟩
  · exact χ.not_repeatedRoot R e hnr hk hrepeated
  · obtain ⟨o, hχ⟩ := hstar.exists_data_colouring χ R e hk (hF i)
    exact (Palette.FaceFamily.deficient_iff_no_colouring_any_order F _).mp hD i o hχ

/-- The conclusion explicitly quantifies over every host vertex order.
The label dichotomy itself has no order hypothesis. -/
theorem not_faceColouring_any_order_of_rootFace_dichotomy [hV : DecidableEq V]
    [Fintype D] [DecidableEq D]
    (F : ∀ i, KGraph k (C i)) (H : KGraph k V)
    (hk : 0 < k) (hF : ∀ i, (F i).edges.Nonempty)
    (hlabels : ∀ ρ : Face (k - 1) V → Option (Fin q),
      RepeatedRoot H ρ ∨ ∃ i, AllStarCopy (F i) H ρ)
    {T : Palette k D} (hT : Palette.RootClass (Palette.FaceFamily.palette F) q T) :
    ∀ o : LinearOrder V, letI : LinearOrder V := o
      ¬ Nonempty (FaceColouring H T) := by
  intro o
  let : LinearOrder V := o
  have hdec : hV = (fun a b => @LinearOrder.toDecidableEq V o a b) :=
    Subsingleton.elim _ _
  rw [hdec] at hlabels
  exact not_faceColouring_of_rootFace_dichotomy F H hk hF hlabels hT

end SingletonTransfer.KGraph
