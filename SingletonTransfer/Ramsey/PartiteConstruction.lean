module

public import SingletonTransfer.Ramsey.PartiteStructures
public import SingletonTransfer.Ramsey.Partite

/-!
# Finite partite construction over a fixed set of parts

Hales--Jewett focuses the labels above one selected set of parts. Free
attachment extends the selected local copy to the whole structure. Iterating
over all sets of parts gives a copy whose marked-face label depends only on
the projection onto the parts.
-/

@[expose] public section

namespace SingletonTransfer.Partite

universe u v w
variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {V : I → Type u} [∀ i, Fintype (V i)]
  {C : Type v} [DecidableEq C]
  (κ : Type w) [Fintype κ] [Nonempty κ]

omit [Fintype I] in
/-- Focus all marked faces above one set of parts, preserving the entire
partial colouring of the old structure. -/
theorem exists_focused_extension (P : Structure d I V C) (S : Face d I) (c : C) :
    ∃ (W : I → Type u) (_ : ∀ i, Fintype (W i)) (Q : Structure d I W C),
      ∀ χ : ∀ s : Face d I, Tuple W s → κ,
        ∃ e : Embedding P Q, ∃ a : κ,
          ∀ x : Tuple V S, P.colour S x = some c →
            χ S (mapTuple e.maps x) = a := by
  classical
  obtain ⟨n, _hn, hpower⟩ := Ramsey.exists_partite_power_ramsey_embedding
    (P.colour S) (some c) κ
  let W₀ : I → Type u := fun i => Fin n → V i
  let D : Tuple W₀ S → Option C := Ramsey.partitePowerColour (P.colour S) (some c)
  let W := Attach P S D
  let : ∀ i, Fintype (W i) := fun _ => inferInstance
  refine ⟨W, inferInstance, amalgam P S D, ?_⟩
  intro χ
  obtain ⟨e, he, a, ha⟩ := hpower (fun x => χ S (fun i => Sum.inl (x i)))
  let e' : LocalEmbedding P S D := ⟨e, he⟩
  refine ⟨attachEmbedding P S D e', a, ?_⟩
  intro x hx
  have htuple : mapTuple (attachEmbedding P S D e').maps x =
      (fun i => Sum.inl (e i (x i))) := by
    funext i
    exact attachMap_inside P S D e' i (x i)
  rw [htuple]
  exact ha x hx

omit [Fintype I] in
/-- Focus a finite collection of projected faces simultaneously. The color
chosen above each projected face may depend on that face. -/
theorem exists_canonical_extension (P : Structure d I V C) (c : C)
    (T : Finset (Face d I)) :
    ∃ (W : I → Type u) (_ : ∀ i, Fintype (W i)) (Q : Structure d I W C),
      ∀ χ : ∀ s : Face d I, Tuple W s → κ,
        ∃ e : Embedding P Q,
          ∀ s ∈ T, ∃ a : κ, ∀ x : Tuple V s,
            P.colour s x = some c → χ s (mapTuple e.maps x) = a := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨V, inferInstance, P, fun _ => ⟨Embedding.refl P, ?_⟩⟩
    simp
  | @insert S T hST ih =>
    obtain ⟨W, hW, Q, hQ⟩ := ih
    let : ∀ i, Fintype (W i) := hW
    obtain ⟨U, hU, R, hR⟩ := exists_focused_extension κ Q S c
    let : ∀ i, Fintype (U i) := hU
    refine ⟨U, hU, R, ?_⟩
    intro χ
    obtain ⟨g, a, ha⟩ := hR χ
    obtain ⟨f, hf⟩ := hQ (fun s x => χ s (mapTuple g.maps x))
    refine ⟨g.comp f, ?_⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hsT
    · refine ⟨a, ?_⟩
      intro x hx
      exact ha (mapTuple f.maps x) (by rw [f.map_colour, hx])
    · obtain ⟨b, hb⟩ := hf s hsT
      exact ⟨b, hb⟩

/-- In the final copy, every marked face label depends only on its part set. -/
theorem exists_projection_canonical_extension (P : Structure d I V C) (c : C) :
    ∃ (W : I → Type u) (_ : ∀ i, Fintype (W i)) (Q : Structure d I W C),
      ∀ χ : ∀ s : Face d I, Tuple W s → κ,
        ∃ e : Embedding P Q, ∃ a : Face d I → κ,
          ∀ s x, P.colour s x = some c → χ s (mapTuple e.maps x) = a s := by
  classical
  obtain ⟨W, hW, Q, hQ⟩ := exists_canonical_extension κ P c Finset.univ
  refine ⟨W, hW, Q, ?_⟩
  intro χ
  obtain ⟨e, he⟩ := hQ χ
  choose a ha using fun s => he s (Finset.mem_univ s)
  exact ⟨e, a, ha⟩

end SingletonTransfer.Partite

