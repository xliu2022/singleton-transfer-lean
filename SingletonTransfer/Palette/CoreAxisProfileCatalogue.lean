module

public import SingletonTransfer.Palette.CoreAxisTypes
public import SingletonTransfer.Palette.TypedPatternCatalogue

/-! # The finite catalogue of common-profile core-axis patterns

One complete proper-face profile in each coordinate is retained throughout
an input pattern. This finite subcatalogue suffices for the actual product
selector, whose root and data tests have exactly this form.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset

universe u v w z y

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  [∀ i J, Fintype (C i J)]
  {κ : Type y} [Fintype κ] {n : κ → ℕ}

abbrev EdgePattern (P : ∀ i, CoreFacePalette s (B i) (A i) (C i)) :=
  Σ p : Profiles C, {t : Fin (s + 1) → TypeSpace B A //
    KGraph.tupleEdge t ∈ (profileGraph P p).edges}

abbrev InputPattern (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (F : ∀ a, KGraph (s + 1) (Fin (n a))) :=
  Σ p : Profiles C, Σ a : κ, {t : Fin (n a) → TypeSpace B A //
    ∀ E ∈ (F a).edges, E.image t ∈ (profileGraph P p).edges}

abbrev ProfileCatalogue (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (F : ∀ a, KGraph (s + 1) (Fin (n a))) := EdgePattern P ⊕ InputPattern P F

instance (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (F : ∀ a, KGraph (s + 1) (Fin (n a))) : Fintype (ProfileCatalogue P F) :=
  Fintype.ofFinite (EdgePattern P ⊕ InputPattern P F)

def patternOrder (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (F : ∀ a, KGraph (s + 1) (Fin (n a))) : ProfileCatalogue P F → ℕ
  | Sum.inl _ => s + 1
  | Sum.inr p => n p.2.1

def patternType (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (F : ∀ a, KGraph (s + 1) (Fin (n a))) :
    ∀ p : ProfileCatalogue P F, Fin (patternOrder P F p) → TypeSpace B A
  | Sum.inl p => p.2.val
  | Sum.inr p => p.2.2.val

def patternGraph (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (F : ∀ a, KGraph (s + 1) (Fin (n a))) :
    ∀ p : ProfileCatalogue P F, KGraph (s + 1) (Fin (patternOrder P F p))
  | Sum.inl _ => TypedFaceRule.singleEdge (s + 1)
  | Sum.inr p => F p.2.1

def patternProfile (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (F : ∀ a, KGraph (s + 1) (Fin (n a))) : ProfileCatalogue P F → Profiles C
  | Sum.inl p => p.1
  | Sum.inr p => p.1

omit [∀ i J, Fintype (C i J)] [Fintype κ] in
theorem pattern_profile_edge (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (F : ∀ a, KGraph (s + 1) (Fin (n a))) (p : ProfileCatalogue P F)
    (E : Finset (Fin (patternOrder P F p))) (hE : E ∈ (patternGraph P F p).edges) :
    E.image (patternType P F p) ∈ (profileGraph P (patternProfile P F p)).edges := by
  cases p with
  | inl p =>
    have he : E = univ := mem_singleton.mp hE
    subst E
    exact p.2.property
  | inr p => exact p.2.2.property E hE

omit [∀ i J, Fintype (C i J)] [Fintype κ] in
theorem patternOrder_le (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (F : ∀ a, KGraph (s + 1) (Fin (n a))) {H : ℕ} (hs : s + 1 ≤ H)
    (hn : ∀ a, n a ≤ H) (p : ProfileCatalogue P F) : patternOrder P F p ≤ H := by
  cases p with
  | inl _ => exact hs
  | inr p => exact hn p.2.1

omit [∀ i J, Fintype (C i J)] [Fintype κ] in
theorem admissible_of_profile_catalogue
    (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (F : ∀ a, KGraph (s + 1) (Fin (n a))) {R : Type*}
    (χ : TypeSpace B A → Option R)
    (hχ : TypedPattern.Admissible F (patternOrder P F) (patternType P F) (patternGraph P F) χ) :
    Admissible P F χ := by
  constructor
  · intro p l E hE hcolor
    let u := KGraph.enumerate E ((profileGraph P p).uniform E hE)
    have hu : KGraph.tupleEdge u = E := KGraph.tupleEdge_enumerate E ((profileGraph P p).uniform E hE)
    let a : ProfileCatalogue P F := Sum.inl ⟨p, u, hu.symm ▸ hE⟩
    obtain ⟨J, hJ⟩ := hχ a
    apply J.independent l univ (mem_singleton_self _)
    intro d _
    rw [hJ]
    exact hcolor (u d) (hu ▸ KGraph.mem_tupleEdge.mpr ⟨d, rfl⟩)
  · intro p a f
    let b : ProfileCatalogue P F := Sum.inr ⟨p, a, f, f.map_edge⟩
    obtain ⟨J, hJ⟩ := hχ b
    obtain ⟨v, hv⟩ := J.data_free a (KGraph.Embedding.refl (F a))
    refine ⟨v, ?_⟩
    have hc : J.color v = χ (f v) := congrFun hJ v
    intro he
    exact hv (hc.trans he)

end SingletonTransfer.CoreAxis
