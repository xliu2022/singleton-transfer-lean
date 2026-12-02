module

public import SingletonTransfer.Palette.Clone

/-!
# Induced palettes

Restriction keeps the actual ambient colors in the chosen finite set, including
isolated colors. Homomorphisms can be restricted whenever their color images lie
in the chosen set.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w
variable {k : ℕ} {V : Type u} {W : Type v} {U : Type w}

/-- The induced relation on the subtype of colors belonging to `s`. -/
noncomputable def induce (P : Palette k V) (s : Finset V) : Palette k s :=
  P.clone Subtype.val

@[simp] theorem mem_induce {P : Palette k V} {s : Finset V} {t : Fin k → s} :
    t ∈ (P.induce s).tuples ↔ (Subtype.val ∘ t) ∈ P.tuples := mem_clone

/-- Inclusion of an induced palette into its ambient palette. -/
noncomputable def induceHom (P : Palette k V) (s : Finset V) : Hom (P.induce s) P :=
  cloneProjection P Subtype.val

@[simp] theorem induceHom_apply (P : Palette k V) (s : Finset V) (v : s) :
    induceHom P s v = v.val := rfl

/-- Restrict the codomain of a homomorphism to a set containing its full image. -/
noncomputable def Hom.toInduce {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) (s : Finset W) (h : ∀ v, f v ∈ s) : Hom P (Q.induce s) where
  toFun := fun v => ⟨f v, h v⟩
  map_tuple := fun t ht => mem_induce.mpr (f.map_tuple t ht)

@[simp] theorem Hom.toInduce_apply {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) (s : Finset W) (h : ∀ v, f v ∈ s) (v : V) :
    (f.toInduce s h v).val = f v := rfl

/-- Restrict both ends of a homomorphism. -/
noncomputable def Hom.induce {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) (s : Finset V) (t : Finset W)
    (h : ∀ v ∈ s, f v ∈ t) : Hom (P.induce s) (Q.induce t) :=
  (f.comp (induceHom P s)).toInduce t (fun v => h v.val v.property)

@[simp] theorem Hom.induce_apply {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) (s : Finset V) (t : Finset W)
    (h : ∀ v ∈ s, f v ∈ t) (v : s) :
    (f.induce s t h v).val = f v.val := rfl

/-- Inclusion between two induced palettes. -/
noncomputable def induceMonoHom (P : Palette k V) {s t : Finset V} (hst : s ⊆ t) :
    Hom (P.induce s) (P.induce t) :=
  (Hom.refl P).induce s t (fun _ hv => hst hv)

@[simp] theorem induceMonoHom_apply (P : Palette k V) {s t : Finset V}
    (hst : s ⊆ t) (v : s) : (induceMonoHom P hst v).val = v.val := rfl

theorem Rainbow.induce {P : Palette k V} (hP : P.Rainbow) (s : Finset V) :
    (P.induce s).Rainbow := hP.clone Subtype.val

theorem Symmetric.induce {P : Palette k V} (hP : P.Symmetric) (s : Finset V) :
    (P.induce s).Symmetric := hP.clone Subtype.val

/-- A homomorphism into a larger induced palette has its full image there. -/
noncomputable def induceUnivHom [Fintype V] (P : Palette k V) :
    Hom P (P.induce Finset.univ) :=
  (Hom.refl P).toInduce Finset.univ (fun v => Finset.mem_univ v)

/-- The full image of a homomorphism is a finite color witness. -/
noncomputable def Hom.colorImage [Fintype V] {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) : Finset W := by
  classical
  exact Finset.univ.image f

@[simp] theorem Hom.mem_colorImage [Fintype V] {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) (w : W) : w ∈ f.colorImage ↔ ∃ v, f v = w := by
  classical
  simp [Hom.colorImage]

theorem Hom.mem_colorImage_self [Fintype V] {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) (v : V) : f v ∈ f.colorImage := f.mem_colorImage _ |>.mpr ⟨v, rfl⟩

theorem Hom.card_colorImage_le [Fintype V] {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) : f.colorImage.card ≤ Fintype.card V := by
  classical
  exact Finset.card_image_le.trans_eq (Finset.card_univ)

noncomputable def Hom.toColorImage [Fintype V] {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) : Hom P (Q.induce f.colorImage) :=
  f.toInduce f.colorImage f.mem_colorImage_self

/-- Add one isolated color, without creating any allowed tuple. -/
noncomputable def addIsolated (P : Palette k V) : Palette k (V ⊕ Unit) := by
  classical
  exact P.image Sum.inl

@[simp] theorem mem_addIsolated {P : Palette k V} {t : Fin k → V ⊕ Unit} :
    t ∈ P.addIsolated.tuples ↔ ∃ s ∈ P.tuples, Sum.inl ∘ s = t := by
  classical
  exact mem_image

noncomputable def addIsolatedHom (P : Palette k V) : Hom P P.addIsolated where
  toFun := Sum.inl
  map_tuple := fun t ht => mem_addIsolated.mpr ⟨t, ht, rfl⟩

/-- Fold the extra isolated color onto any existing data color. -/
noncomputable def foldIsolatedHom (P : Palette k V) (v : V) : Hom P.addIsolated P where
  toFun := Sum.elim id (fun _ => v)
  map_tuple := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_addIsolated.mp ht
    simpa [Function.comp_def] using hs

/-- A bijective image admits the inverse color homomorphism. -/
noncomputable def imageEquivBack [DecidableEq W] (P : Palette k V) (e : V ≃ W) :
    Hom (P.image e) P where
  toFun := e.symm
  map_tuple := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    simpa [Function.comp_def] using hs

end SingletonTransfer.Palette
