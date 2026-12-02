module

public import SingletonTransfer.Palette.FaceColouring
public import SingletonTransfer.Palette.RootLabelling

/-!
# Root labels on unordered faces

The two alternatives used by the face compiler concern unordered faces and
actual graph embeddings. They therefore do not depend on a vertex order.
For an ordered face colouring, repeated roots are forbidden by the target
palette. An all-star copy inherits a colouring by the deleted data palette;
faces belonging to no edge are filled using one actual data colour.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w

variable {k q : ℕ} {V : Type u} {W : Type v} {C : Type w}

/-- Two different faces of one edge carry the same distinguished root. -/
def RepeatedRoot (H : KGraph k V) (ρ : Face (k - 1) V → Option (Fin q)) : Prop :=
  ∃ e ∈ H.edges, ∃ s t : Face (k - 1) V, ∃ r : Fin q,
    s.val ⊆ e ∧ t.val ⊆ e ∧ s ≠ t ∧ ρ s = some r ∧ ρ t = some r

/-- An actual copy whose edge-faces all carry the data label. Isolated
vertices are included in the embedding, and non-edge faces are unrestricted. -/
def AllStarCopy [DecidableEq W] (F : KGraph k V) (H : KGraph k W)
    (ρ : Face (k - 1) W → Option (Fin q)) : Prop :=
  ∃ f : Embedding F H, ∀ e ∈ F.edges, ∀ s : Face (k - 1) V,
    s.val ⊆ e → ρ (Face.map ⟨f, f.injective⟩ s) = none

section Ordered

variable [LinearOrder V]

/-- The unordered repetition condition is exactly repetition in an ordered
edge tuple. The statement is valid for every chosen vertex order. -/
theorem repeatedRoot_iff_not_noRepeatedRootLabels (H : KGraph k V)
    (hk : 0 < k) (ρ : Face (k - 1) V → Option (Fin q)) :
    RepeatedRoot H ρ ↔ ¬ Palette.NoRepeatedRootLabels H.facePalette ρ := by
  constructor
  · rintro ⟨e, he, s, t, r, hs, ht, hst, hsr, htr⟩ hρ
    obtain ⟨i, hi⟩ := faceTuple_surjective e (H.uniform e he) hk s hs
    obtain ⟨j, hj⟩ := faceTuple_surjective e (H.uniform e he) hk t ht
    have hij := hρ _ (faceTuple_mem_facePalette H e he) i j r
      (hi ▸ hsr) (hj ▸ htr)
    exact hst (hi.symm.trans ((congrArg (faceTuple e (H.uniform e he)) hij).trans hj))
  · intro hρ
    obtain ⟨t, ht, i, j, r, hij, hi, hj⟩ :=
      (Palette.not_noRepeatedRootLabels_iff H.facePalette ρ).mp hρ
    obtain ⟨e, rfl⟩ := mem_facePalette.mp ht
    exact ⟨e.val, e.property, faceTuple e.val (H.uniform _ e.property) i,
      faceTuple e.val (H.uniform _ e.property) j, r,
      faceTuple_subset _ _ _, faceTuple_subset _ _ _,
      fun h => hij (faceTuple_injective _ _ h), hi, hj⟩

namespace FaceColouring

variable {H : KGraph k V} {P : Palette k C}

/-- Pulling back the target's distinguished roots cannot repeat a root on
two different faces of a source edge. -/
theorem not_repeatedRoot [DecidableEq C] (χ : FaceColouring H P)
    (R : Finset C) (e : R ↪ Fin q) (hR : Palette.NoRepeatedRoots P R)
    (hk : 0 < k) : ¬ RepeatedRoot H (Palette.rootLabelsOfSet R e ∘ χ) := by
  intro h
  exact (repeatedRoot_iff_not_noRepeatedRootLabels H hk _).mp h
    (hR.pullback_rootLabels χ e)

/-- Restrict the edge-face colours to a data set. A chosen data colour fills
every remaining face, so the new colouring is defined on the full face type. -/
noncomputable def restrictEdgeFaces [DecidableEq C] (χ : FaceColouring H P)
    (S : Finset C) (c₀ : S)
    (hχ : ∀ e ∈ H.edges, ∀ s : Face (k - 1) V, s.val ⊆ e → χ s ∈ S) :
    FaceColouring H (P.induce S) := by
  classical
  let ψ : Face (k - 1) V → S :=
    fun s => if hs : χ s ∈ S then ⟨χ s, hs⟩ else c₀
  apply ofEdgeMap ψ
  intro e he
  apply Palette.mem_induce.mpr
  have htuple : Subtype.val ∘ (ψ ∘ faceTuple e (H.uniform e he)) =
      χ ∘ faceTuple e (H.uniform e he) := by
    funext i
    simp only [Function.comp_apply, ψ,
      dite_eq_left (hχ e he _ (faceTuple_subset _ _ _))]
  rw [htuple]
  exact χ.map_edge e he

/-- A positive-size edge supplies the data colour needed to fill non-edge
faces. No separate nonemptiness assumption on the data palette is required. -/
theorem exists_restrictEdgeFaces [DecidableEq C] (χ : FaceColouring H P)
    (S : Finset C) (hk : 0 < k) (hH : H.edges.Nonempty)
    (hχ : ∀ e ∈ H.edges, ∀ s : Face (k - 1) V, s.val ⊆ e → χ s ∈ S) :
    Nonempty (FaceColouring H (P.induce S)) := by
  obtain ⟨e, he⟩ := hH
  let s := faceTuple e (H.uniform e he) ⟨0, hk⟩
  exact ⟨χ.restrictEdgeFaces S ⟨χ s, hχ e he s (faceTuple_subset _ _ _)⟩ hχ⟩

end FaceColouring

end Ordered

/-- Pull back the host order along the actual copy and retain only data
colours. The returned order is on every source vertex, including isolates. -/
theorem AllStarCopy.exists_data_colouring [LinearOrder W] [Fintype C] [DecidableEq C]
    {F : KGraph k V} {H : KGraph k W} {P : Palette k C}
    (χ : FaceColouring H P) (R : Finset C) (e : R ↪ Fin q)
    (hstar : AllStarCopy F H (Palette.rootLabelsOfSet R e ∘ χ))
    (hk : 0 < k) (hF : F.edges.Nonempty) :
    ∃ o : LinearOrder V, letI : LinearOrder V := o
      Nonempty (FaceColouring F (P.induce Rᶜ)) := by
  obtain ⟨f, hf⟩ := hstar
  let o : LinearOrder V := LinearOrder.lift' f f.injective
  let : LinearOrder V := o
  have hmono : StrictMono f := fun _ _ h => h
  let ψ : FaceColouring F P := χ.pullback f hmono
  refine ⟨o, ψ.exists_restrictEdgeFaces Rᶜ hk hF ?_⟩
  intro a ha s hs
  apply Finset.mem_compl.mpr
  apply (Palette.rootLabelsOfSet_eq_none R e _).mp
  exact hf a ha s hs

end SingletonTransfer.KGraph
