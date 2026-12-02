module

public import SingletonTransfer.Ramsey.FiniteSets

/-! One increasing index set homogenizes any finite list of finite face colours. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Ramsey

universe u v
attribute [local instance] Classical.propDecidable

variable {ι : Type u} {C : ι → Type v} [∀ i, Fintype (C i)]
  [∀ i, Nonempty (C i)]

theorem exists_mono_face_family_on (d : ι → ℕ) (T : Finset ι) (m : ℕ) :
    ∃ n : ℕ, ∀ χ : ∀ i, Face (d i) (Fin n) → C i,
      ∃ f : Fin m ↪o Fin n, ∀ i ∈ T, ∃ c : C i,
        ∀ e : Face (d i) (Fin m), χ i (Face.map f.toEmbedding e) = c := by
  induction T using Finset.induction_on generalizing m with
  | empty =>
    refine ⟨m, ?_⟩
    intro χ
    exact ⟨(OrderIso.refl _).toOrderEmbedding, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i T hi ih =>
    obtain ⟨n, hn⟩ := ih m
    obtain ⟨N, hN⟩ := exists_mono_faces (d i) n (C i)
    refine ⟨N, ?_⟩
    intro χ
    obtain ⟨g, c, hc⟩ := hN (χ i)
    obtain ⟨f, hf⟩ := hn (fun j e => χ j (Face.map g.toEmbedding e))
    refine ⟨f.trans g, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · refine ⟨c, ?_⟩
      intro e
      rw [show Face.map (f.trans g).toEmbedding e =
        Face.map g.toEmbedding (Face.map f.toEmbedding e) from
        (Face.map_comp f.toEmbedding g.toEmbedding e).symm]
      exact hc (Face.map f.toEmbedding e)
    · obtain ⟨c', hc'⟩ := hf j hj
      refine ⟨c', ?_⟩
      intro e
      rw [show Face.map (f.trans g).toEmbedding e =
        Face.map g.toEmbedding (Face.map f.toEmbedding e) from
        (Face.map_comp f.toEmbedding g.toEmbedding e).symm]
      exact hc' e

theorem exists_mono_face_family [Fintype ι] (d : ι → ℕ) (m : ℕ) :
    ∃ n : ℕ, ∀ χ : ∀ i, Face (d i) (Fin n) → C i,
      ∃ f : Fin m ↪o Fin n, ∃ c : ∀ i, C i,
        ∀ i (e : Face (d i) (Fin m)), χ i (Face.map f.toEmbedding e) = c i := by
  obtain ⟨n, hn⟩ := exists_mono_face_family_on (C := C) d Finset.univ m
  refine ⟨n, ?_⟩
  intro χ
  obtain ⟨f, hf⟩ := hn χ
  choose c hc using fun i => hf i (Finset.mem_univ _)
  exact ⟨f, c, hc⟩

end SingletonTransfer.Ramsey
