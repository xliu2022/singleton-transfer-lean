module

public import SingletonTransfer.Theorems.SingleCoreAxisSelector
public import SingletonTransfer.Palette.CoreAxisColouredComputation

/-!
# Exact manuscript axis types and the full coloured compiler

The admissible coloring is defined only on points with zero or one core
coordinate. The selector proved on this exact domain accepts the stronger
admissibility returned by the arbitrary actual-face compiler.
-/

@[expose] public section

namespace SingletonTransfer.SingleCoreAxis

open Finset

universe u v w z y x a b

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}

def toAmbient (x : TypeSpace B A) : CoreAxis.TypeSpace B A := ⟨x.val, x.property.1⟩

omit [Fintype I] [DecidableEq I] [Nonempty I]
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem toAmbient_injective : Function.Injective (toAmbient (B := B) (A := A)) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : CoreAxis.TypeSpace B A => z.val) h)

omit [Fintype I] [DecidableEq I] [Nonempty I]
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem atMostOneCore (x : TypeSpace B A) (i j : I) (b : B i) (c : B j)
    (hi : x.val i = Sum.inl b) (hj : x.val j = Sum.inl c) : i = j :=
  x.property.2 i j b c hi hj

noncomputable section

attribute [local instance] Classical.propDecidable

def ambientProfileHom (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (p : Profiles C) : KGraph.Hom (profileGraph P p) (CoreAxis.profileGraph P p) where
  toFun := toAmbient
  map_edge := by
    intro E hE
    apply KGraph.mem_clone.mpr
    refine ⟨?_, ?_⟩
    · rw [card_image_of_injective _ toAmbient_injective]
      exact (profileGraph P p).uniform E hE
    · simpa only [image_image, Function.comp_def, toAmbient] using (KGraph.mem_clone.mp hE).2

theorem colouredPattern_of_profile
    (P : ∀ i, CoreFacePalette s (B i) (A i) (C i)) (p : Profiles C)
    {Z : Type y} [Fintype Z] [DecidableEq Z] (H : KGraph (s + 1) Z)
    (type : Z → TypeSpace B A)
    (h : ∀ E ∈ H.edges, E.image type ∈ (profileGraph P p).edges) :
    CoreAxis.ColouredPattern P H (toAmbient ∘ type) (fun _ => p) := by
  have hvalid : ∀ E ∈ H.edges, ∃ p' : CoreAxis.Profiles C,
      E.image (toAmbient ∘ type) ∈ (CoreAxis.profileGraph P p').edges ∧
      ∀ S ⊆ E, 2 ≤ S.card → (fun _ => p) S = p' := by
    intro E hE
    refine ⟨p, ?_, fun _ _ _ => rfl⟩
    simpa only [image_image, Function.comp_def, ambientProfileHom] using
      (ambientProfileHom P p).map_edge _ (h E hE)
  exact fun i => (CoreAxis.formalHom P H (toAmbient ∘ type) (fun _ => p) hvalid i).map_edge

variable {κ : Type x} [Fintype κ] {n : κ → ℕ}
  (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
  (F : ∀ a, KGraph (s + 1) (Fin (n a)))

omit [Fintype κ] in
/-- Arbitrary actual-face admissibility supplies every test used by the
selector on the exact axis domain, without extending its coloring. -/
theorem admissible_of_coloured {R : Type*} (χ : TypeSpace B A → Option R)
    (hχ : CoreAxis.ColouredAdmissible toAmbient P F χ) : Admissible P F χ := by
  constructor
  · intro p l E hE hcolor
    let t := KGraph.enumerate E ((profileGraph P p).uniform E hE)
    have ht : KGraph.tupleEdge t = E := KGraph.tupleEdge_enumerate E _
    apply hχ.1 t (fun _ => p) (colouredPattern_of_profile P p
      (TypedFaceRule.singleEdge (s + 1)) t ?_) l
    · intro j
      exact hcolor (t j) (ht ▸ KGraph.mem_tupleEdge.mpr ⟨j, rfl⟩)
    · intro E₀ hE₀
      have he : E₀ = univ := mem_singleton.mp hE₀
      subst E₀
      change KGraph.tupleEdge t ∈ (profileGraph P p).edges
      rw [ht]
      exact hE
  · intro p a f
    exact hχ.2 a f (fun _ => p) (colouredPattern_of_profile P p (F a) f f.map_edge)

end

variable {κ : Type x} [Fintype κ] {n : κ → ℕ}
  (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
  (F : ∀ a, KGraph (s + 1) (Fin (n a)))

variable [∀ i J, Fintype (C i J)] [∀ i J, DecidableEq (C i J)]

/-- The compiler order on the precise zero/one-core type space. -/
def universalOrder (R : Type a) [Fintype R] (H : ℕ) : ℕ :=
  CoreAxis.colouredUniversalOrder (toAmbient (B := B) (A := A)) P F R H

theorem universalOrder_spec [∀ i J, Nonempty (C i J)]
    (R : Type a) [Fintype R] {H : ℕ} (hs : s + 1 ≤ H) (hn : ∀ a, n a ≤ H)
    (U : I → Type b) [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (t : ∀ i, U i → A i) (cells : ∀ i, Finset (U i) → FacePalette.Profile (C i))
    (hU : ∀ i, FacePalette.Universal (universalOrder P F R H) (t i) (cells i)) :
    Nonempty (KGraph.Embedding (CoreAxis.colouredCompilerGraph toAmbient P F R hs hn)
      (KGraph.pi (fun i => (P i).realizationGraph (t i) (cells i)))) ∧
    (Nonempty (KGraph.JoinPartition F
      (KGraph.pi (fun i => (P i).realizationGraph (t i) (cells i))) R) →
      ∃ χ : TypeSpace B A → Option R,
        CoreAxis.ColouredAdmissible toAmbient P F χ ∧ Admissible P F χ) := by
  obtain ⟨hemb, hcolor⟩ := CoreAxis.colouredUniversalOrder_spec toAmbient P F R hs hn U t cells hU
  refine ⟨hemb, ?_⟩
  intro hJ
  obtain ⟨χ, hχ⟩ := hcolor hJ
  exact ⟨χ, hχ, admissible_of_coloured P F χ hχ⟩

end SingletonTransfer.SingleCoreAxis
