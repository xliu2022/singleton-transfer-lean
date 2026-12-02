module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

/-!
# Finite palettes and their homomorphisms

A palette is an actual finite relation on an explicit color type. Colors which
occur in no tuple are retained. A homomorphism need not be injective.
-/

@[expose] public section

namespace SingletonTransfer

universe u v w

structure Palette (k : ℕ) (V : Type u) where
  tuples : Finset (Fin k → V)

namespace Palette

variable {k : ℕ} {V : Type u} {W : Type v} {U : Type w}

/-- A palette homomorphism preserves every allowed tuple. -/
structure Hom (P : Palette k V) (Q : Palette k W) where
  toFun : V → W
  map_tuple : ∀ t ∈ P.tuples, (toFun ∘ t) ∈ Q.tuples

instance {P : Palette k V} {Q : Palette k W} :
    CoeFun (Hom P Q) (fun _ => V → W) := ⟨Hom.toFun⟩

namespace Hom

@[ext] theorem ext {P : Palette k V} {Q : Palette k W} {f g : Hom P Q}
    (h : ∀ v, f v = g v) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

def refl (P : Palette k V) : Hom P P where
  toFun := id
  map_tuple := fun _ ht => ht

def comp {P : Palette k V} {Q : Palette k W} {R : Palette k U}
    (g : Hom Q R) (f : Hom P Q) : Hom P R where
  toFun := g ∘ f
  map_tuple := fun t ht => g.map_tuple (f ∘ t) (f.map_tuple t ht)

@[simp] theorem refl_apply (P : Palette k V) (v : V) : refl P v = v := rfl

@[simp] theorem comp_apply {P : Palette k V} {Q : Palette k W} {R : Palette k U}
    (g : Hom Q R) (f : Hom P Q) (v : V) : g.comp f v = g (f v) := rfl

end Hom

/-- No allowed tuple repeats a color. -/
def Rainbow (P : Palette k V) : Prop :=
  ∀ t ∈ P.tuples, Function.Injective t

/-- Every permutation of the coordinates of an allowed tuple is allowed. -/
def Symmetric (P : Palette k V) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) t, t ∈ P.tuples → (t ∘ σ) ∈ P.tuples

theorem Symmetric.mem_comp_iff {P : Palette k V} (hP : P.Symmetric)
    (σ : Equiv.Perm (Fin k)) (t : Fin k → V) :
    (t ∘ σ) ∈ P.tuples ↔ t ∈ P.tuples := by
  constructor
  · intro ht
    have h := hP σ.symm (t ∘ σ) ht
    simpa [Function.comp_def] using h
  · exact hP σ t

/-- Homomorphism-freeness, with the host written first. -/
def HomFree (P : Palette k V) (A : Palette k W) : Prop := ¬ Nonempty (Hom A P)

theorem HomFree.precomp {P : Palette k V} {Q : Palette k W} {A : Palette k U}
    (h : Q.HomFree A) (f : Hom P Q) : P.HomFree A := by
  rintro ⟨g⟩
  exact h ⟨f.comp g⟩

/-- The palette with no allowed tuples. Its ambient colors are retained. -/
def empty (k : ℕ) (V : Type u) : Palette k V := ⟨∅⟩

@[simp] theorem tuples_empty : (empty k V).tuples = ∅ := rfl

theorem rainbow_empty : (empty k V).Rainbow := by
  intro t ht
  simp at ht

theorem symmetric_empty : (empty k V).Symmetric := by
  intro σ t ht
  simp at ht

/-- Inclusion of finite relations induces the identity color homomorphism. -/
def homOfSubset {P Q : Palette k V} (h : P.tuples ⊆ Q.tuples) : Hom P Q where
  toFun := id
  map_tuple := fun _ ht => h ht

theorem Rainbow.of_subset {P Q : Palette k V} (hQ : Q.Rainbow)
    (h : P.tuples ⊆ Q.tuples) : P.Rainbow := fun t ht => hQ t (h ht)

section Image
variable [DecidableEq W]

/-- The actual image relation under a map of colors. -/
def image (P : Palette k V) (f : V → W) : Palette k W where
  tuples := P.tuples.image (fun t => f ∘ t)

@[simp] theorem mem_image {P : Palette k V} {f : V → W} {t : Fin k → W} :
    t ∈ (P.image f).tuples ↔ ∃ s ∈ P.tuples, f ∘ s = t :=
  Finset.mem_image

def toImage (P : Palette k V) (f : V → W) : Hom P (P.image f) where
  toFun := f
  map_tuple := fun t ht => Finset.mem_image.mpr ⟨t, ht, rfl⟩

theorem Rainbow.image {P : Palette k V} (hP : P.Rainbow) {f : V → W}
    (hf : Function.Injective f) : (P.image f).Rainbow := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  exact hf.comp (hP s hs)

theorem Symmetric.image {P : Palette k V} (hP : P.Symmetric) (f : V → W) :
    (P.image f).Symmetric := by
  intro σ t ht
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨s ∘ σ, hP σ s hs, rfl⟩

end Image
end Palette
end SingletonTransfer
