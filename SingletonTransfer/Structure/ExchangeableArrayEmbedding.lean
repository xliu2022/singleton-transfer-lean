module

public import SingletonTransfer.Structure.ExchangeableArrayIndices
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Exchangeable array laws are invariant under vertex embeddings

Any finite family of face coordinates uses only finitely many vertices.
On those vertices an actual injective vertex map extends to a permutation,
by `Equiv.Perm.exists_extending_pair`.  Permutation invariance therefore
gives equality of every finite marginal.  Uniqueness of projective limits
then gives equality of the actual full array measures.

The color space is an arbitrary measurable space and the vertex type is
arbitrary.  Only finiteness of the actual measure is needed; in particular
the result applies to probability laws.  No finite-color extension theorem
or exchangeable-array representation is used.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory

universe u v w
variable {k : ℕ} {V : Type u} {W : Type v} {C : Type w}

/-- On the actual vertices of any finite face block, an embedding agrees
with an actual permutation of the whole vertex type. -/
theorem exists_perm_agree_faceBlock [DecidableEq V]
    (f : V ↪ V) (J : Finset (Face k V)) :
    ∃ p : Equiv.Perm V, ∀ e ∈ J, mapFace p.toEmbedding e = mapFace f e := by
  let S : Finset V := J.biUnion Subtype.val
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair
    (fun x : S => (x : V)) (fun x : S => f x)
    Subtype.val_injective (f.injective.comp Subtype.val_injective)
  refine ⟨p, ?_⟩
  intro e he
  apply Subtype.ext
  apply Finset.image_congr
  intro x hx
  exact hp ⟨x, Finset.mem_biUnion.mpr ⟨e, he, hx⟩⟩

/-- Permutation invariance identifies the genuine finite marginal after
pullback along any embedding. -/
theorem IsExchangeable.finiteMarginal_relabel_embedding [DecidableEq V]
    [MeasurableSpace C] {μ : Measure (Array k V C)} (hμ : IsExchangeable μ)
    (f : V ↪ V) (J : Finset (Face k V)) :
    (μ.map (relabel f)).map J.restrict = μ.map J.restrict := by
  obtain ⟨p, hp⟩ := exists_perm_agree_faceBlock f J
  have hJ : Measurable (J.restrict (π := fun _ => C)) :=
    .of_eval fun _ => measurable_pi_apply _
  have hcomp : J.restrict ∘ relabel (C := C) f = J.restrict ∘ relabel p.toEmbedding := by
    funext x e
    change x (mapFace f e.val) = x (mapFace p.toEmbedding e.val)
    rw [hp e.val e.property]
  rw [Measure.map_map hJ (measurable_relabel f), hcomp,
    ← Measure.map_map hJ (measurable_relabel p.toEmbedding), hμ p]

/-- A finite exchangeable array law is preserved by every vertex embedding.
The extension from finite marginals uses actual measure uniqueness. -/
theorem IsExchangeable.map_relabel_embedding [DecidableEq V] [MeasurableSpace C]
    {μ : Measure (Array k V C)} [IsFiniteMeasure μ] (hμ : IsExchangeable μ)
    (f : V ↪ V) : μ.map (relabel f) = μ := by
  let P : ∀ J : Finset (Face k V), Measure (J → C) := fun J => μ.map J.restrict
  have hleft : IsProjectiveLimit (μ.map (relabel f)) P :=
    fun J => hμ.finiteMarginal_relabel_embedding f J
  have hright : IsProjectiveLimit μ P := fun _ => rfl
  exact hleft.unique hright

theorem IsExchangeable.measurePreserving_relabel_embedding [DecidableEq V]
    [MeasurableSpace C] {μ : Measure (Array k V C)} [IsFiniteMeasure μ]
    (hμ : IsExchangeable μ) (f : V ↪ V) :
    MeasurePreserving (relabel (k := k) (C := C) f) μ μ :=
  ⟨measurable_relabel f, hμ.map_relabel_embedding f⟩

/-- Exchangeability is transported through an actual equivalence of vertex
types, using conjugation of the actual vertex permutations. -/
theorem IsExchangeable.map_relabel_equiv [DecidableEq V] [DecidableEq W]
    [MeasurableSpace C] {μ : Measure (Array k W C)}
    (hμ : IsExchangeable μ) (p : V ≃ W) :
    IsExchangeable (μ.map (relabel p.toEmbedding)) := by
  intro g
  let h : Equiv.Perm W := p.symm.trans (g.trans p)
  have hemb : g.toEmbedding.trans p.toEmbedding = p.toEmbedding.trans h.toEmbedding := by
    ext x
    simp [h]
  have hcomp : relabel (k := k) (C := C) g.toEmbedding ∘ relabel p.toEmbedding =
      relabel p.toEmbedding ∘ relabel h.toEmbedding := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, ← relabel_comp, ← relabel_comp, hemb]
  calc
    (μ.map (relabel p.toEmbedding)).map (relabel g.toEmbedding) =
        μ.map (relabel g.toEmbedding ∘ relabel p.toEmbedding) :=
      Measure.map_map (measurable_relabel g.toEmbedding) (measurable_relabel p.toEmbedding)
    _ = μ.map (relabel p.toEmbedding ∘ relabel h.toEmbedding) := by rw [hcomp]
    _ = (μ.map (relabel h.toEmbedding)).map (relabel p.toEmbedding) :=
      (Measure.map_map (measurable_relabel p.toEmbedding) (measurable_relabel h.toEmbedding)).symm
    _ = μ.map (relabel p.toEmbedding) := by rw [hμ h]

/-- Transporting to another vertex type and back along the inverse restores
the exact original measure, without any exchangeability assumption. -/
theorem map_relabel_equiv_symm [DecidableEq V] [DecidableEq W] [MeasurableSpace C]
    (μ : Measure (Array k W C)) (p : V ≃ W) :
    (μ.map (relabel p.toEmbedding)).map (relabel p.symm.toEmbedding) = μ :=
  (relabelMeasurableEquiv (k := k) (C := C) p).map_symm_map

/-- After splitting the vertex type by an equivalence, restricting to any
embedded copy of the original vertices recovers the exact original law.
This applies, for example, to the main summand of `ℕ ⊕ ℕ`. -/
theorem IsExchangeable.map_relabel_equiv_restrict [DecidableEq V] [DecidableEq W]
    [MeasurableSpace C] {μ : Measure (Array k V C)} [IsFiniteMeasure μ]
    (hμ : IsExchangeable μ) (p : W ≃ V) (f : V ↪ W) :
    (μ.map (relabel p.toEmbedding)).map (relabel f) = μ := by
  calc
    _ = μ.map (relabel f ∘ relabel p.toEmbedding) :=
      Measure.map_map (measurable_relabel f) (measurable_relabel p.toEmbedding)
    _ = μ.map (relabel (f.trans p.toEmbedding)) := by
      congr 1
      funext x
      exact (relabel_comp f p.toEmbedding x).symm
    _ = μ := hμ.map_relabel_embedding (f.trans p.toEmbedding)

end SingletonTransfer.Structure.ExchangeableArray
