module

public import SingletonTransfer.Hypergraph.Faces
public import Mathlib.Data.Fintype.Pi

/-!
# Finite palettes on all proper faces

Symbols live on typed faces of sizes from two to `k-1`. Allowed top cells
read the complete proper-face profile, so a single global profile gives
consistent symbols on shared faces.
-/

@[expose] public section

namespace SingletonTransfer

universe u v w

abbrev ProperFace (k : ℕ) (A : Type u) :=
  {J : Finset A // 2 ≤ J.card ∧ J.card < k}

namespace FacePalette

variable {k : ℕ} {A : Type u}

abbrev LocalFace (e : Face k A) := {J : ProperFace k A // J.val ⊆ e.val}

abbrev Profile (C : ProperFace k A → Type v) := ∀ J, C J

abbrev LocalProfile (C : ProperFace k A → Type v) (e : Face k A) :=
  ∀ J : LocalFace e, C J.val

def restrict (C : ProperFace k A → Type v) (p : Profile C) (e : Face k A) :
    LocalProfile C e := fun J => p J.val

def mapProfile {C : ProperFace k A → Type v} {D : ProperFace k A → Type w}
    (f : ∀ J, C J → D J) (p : Profile C) : Profile D := fun J => f J (p J)

def mapLocal {C : ProperFace k A → Type v} {D : ProperFace k A → Type w}
    (f : ∀ J, C J → D J) {e : Face k A} (p : LocalProfile C e) :
    LocalProfile D e := fun J => f J.val (p J)

theorem restrict_mapProfile {C : ProperFace k A → Type v} {D : ProperFace k A → Type w}
    (f : ∀ J, C J → D J) (p : Profile C) (e : Face k A) :
    restrict D (mapProfile f p) e = mapLocal f (restrict C p e) := rfl

noncomputable def extend (C : ProperFace k A → Type v) [∀ J, Nonempty (C J)]
    (e : Face k A) (p : LocalProfile C e) : Profile C := by
  classical
  exact fun J => if h : J.val ⊆ e.val then p ⟨J, h⟩ else Classical.choice inferInstance

theorem restrict_extend (C : ProperFace k A → Type v) [∀ J, Nonempty (C J)]
    (e : Face k A) (p : LocalProfile C e) : restrict C (extend C e p) e = p := by
  classical
  funext J
  simp [restrict, extend, J.property]

end FacePalette

structure FacePalette (k : ℕ) (A : Type u) (C : ProperFace k A → Type v) where
  allowed : ∀ e : Face k A, Finset (FacePalette.LocalProfile C e)

namespace FacePalette

variable {k : ℕ} {A : Type u} {C : ProperFace k A → Type v}

def IsClique (P : FacePalette k A C) (U : Finset A) : Prop :=
  ∃ p : Profile C, ∀ e : Face k A, e.val ⊆ U → restrict C p e ∈ P.allowed e

theorem IsClique.mono {P : FacePalette k A C} {U V : Finset A}
    (h : P.IsClique U) (hVU : V ⊆ U) : P.IsClique V := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun e he => hp e (he.trans hVU)⟩

theorem IsClique.support {P : FacePalette k A C} {U : Finset A}
    (h : P.IsClique U) (e : Face k A) (he : e.val ⊆ U) : (P.allowed e).Nonempty := by
  obtain ⟨p, hp⟩ := h
  exact ⟨restrict C p e, hp e he⟩

theorem support_iff_clique [∀ J, Nonempty (C J)] (P : FacePalette k A C) (e : Face k A) :
    (P.allowed e).Nonempty ↔ P.IsClique e.val := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨extend C e p, ?_⟩
    intro f hf
    have hfe : f = e := Subtype.ext (Finset.eq_of_subset_of_card_le hf (by rw [e.property, f.property]))
    subst f
    rwa [restrict_extend]
  · intro h
    exact h.support e (Finset.Subset.refl _)

noncomputable def support [Fintype A] [DecidableEq A] (P : FacePalette k A C) : KGraph k A where
  edges := (Finset.univ.filter fun e : Face k A => (P.allowed e).Nonempty).image Subtype.val
  uniform := by
    intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
    exact f.property

@[simp] theorem mem_support [Fintype A] [DecidableEq A] (P : FacePalette k A C) (e : Face k A) :
    e.val ∈ P.support.edges ↔ (P.allowed e).Nonempty := by
  classical
  simp only [support, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, hfe⟩
    have h : f = e := Subtype.ext hfe
    subst f
    exact hf
  · intro h
    exact ⟨e, h, rfl⟩

end FacePalette

end SingletonTransfer
