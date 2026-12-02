module

public import SingletonTransfer.Palette.BoundedFaceCatalogue

/-! # Every dense actual face palette has a certified bounded catalogue representative -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FaceCatalogue

open Finset

universe u v

attribute [local instance] Classical.propDecidable

variable {s n T : ℕ} {B : Type u} [Fintype B] [DecidableEq B]
  {C : ProperFace (s + 1) (Fin n) → Type v} [∀ J, Fintype (C J)] [∀ J, Nonempty (C J)]

omit [Fintype B] [DecidableEq B] in
theorem exists_bounded_catalogue_representation
    (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ)
    (P : FacePalette (s + 1) (Fin n) C) (links : Face s B → Finset (Fin n))
    (hn : 0 < n) (hT : s + 1 ≤ T)
    (hdegree : P.HasMinAverageCodegree (fun J => Reduced.Sampling.uniformWeight (C J)) (d : ℝ))
    (hcliques : P.UniformCliqueMarginals T)
    (hlinks : ∀ U ∈ R, (d : ℝ) * n ≤ ((links U).card : ℝ))
    (houtside : ∀ U, U ∉ R → links U = ∅) :
    ∃ p : Member (n := n) (T := T) G R d,
      Nonempty (FacePalette.AlphabetMap (decode G p.val).aux P) ∧
      (decode G p.val).links = links := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let p : Code s n T B := ⟨(P.bounded hT).allowed, links⟩
  have haux : (decode G p).aux = P.bounded hT := rfl
  have hvalid : Valid G R d p := by
    refine ⟨?_, ?_, hlinks, houtside⟩
    · rw [haux, P.bounded_support hT]
      simpa only [Fintype.card_fin] using
        hdegree.support (fun _ => Reduced.Sampling.isProbabilityWeight_uniformWeight)
    · rw [haux]
      exact hcliques.bounded hT
  exact ⟨⟨p, hvalid⟩, ⟨P.boundedMap hT⟩, rfl⟩

end SingletonTransfer.FaceCatalogue
