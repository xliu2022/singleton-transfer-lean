module

public import SingletonTransfer.Palette.Forbidden
public import SingletonTransfer.Constructions.RootPalette
public import Mathlib.Data.Fintype.EquivFin

/-!
# The literal class obtained by deleting at most q roots

A distinguished root is an actual color, not a whole fiber of a coloring.
Deleting those colors leaves a palette avoiding the forbidden family.  The
additional condition forbids repeated occurrences of a distinguished root.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w z
variable {k q : ℕ} {V : Type u} {U : Type v} {ι : Type w} {W : ι → Type z}

/-- Every distinguished color occurs at most once in an allowed tuple. -/
def NoRepeatedRoots (P : Palette k V) (R : Finset V) : Prop :=
  ∀ t ∈ P.tuples, ∀ i j, t i ∈ R → t i = t j → i = j

theorem Rainbow.noRepeatedRoots {P : Palette k V} (hP : P.Rainbow) (R : Finset V) :
    NoRepeatedRoots P R := by
  intro t ht i j _ he
  exact hP t ht he

theorem NoRepeatedRoots.of_subset {P Q : Palette k V} {R : Finset V}
    (hQ : NoRepeatedRoots Q R) (h : P.tuples ⊆ Q.tuples) : NoRepeatedRoots P R :=
  fun t ht => hQ t (h ht)

section Finite
variable [Fintype V] [DecidableEq V]

/-- Membership in the paper's root-deletion class. -/
def RootClass (A : ∀ i, Palette k (W i)) (q : ℕ) (P : Palette k V) : Prop :=
  ∃ R : Finset V, R.card ≤ q ∧ NoRepeatedRoots P R ∧ Deficient A (P.induce Rᶜ)

theorem Rainbow.rootClass_iff {A : ∀ i, Palette k (W i)} {P : Palette k V}
    (hP : P.Rainbow) : RootClass A q P ↔
      ∃ R : Finset V, R.card ≤ q ∧ Deficient A (P.induce Rᶜ) := by
  constructor
  · rintro ⟨R, hR, _, hD⟩
    exact ⟨R, hR, hD⟩
  · rintro ⟨R, hR, hD⟩
    exact ⟨R, hR, hP.noRepeatedRoots R, hD⟩

theorem RootClass.mono {A : ∀ i, Palette k (W i)} {P : Palette k V}
    {q r : ℕ} (h : RootClass A q P) (hqr : q ≤ r) : RootClass A r P := by
  obtain ⟨R, hR, hnr, hD⟩ := h
  exact ⟨R, hR.trans hqr, hnr, hD⟩

/-- Every deficient palette belongs to every root class, by choosing no roots. -/
theorem Deficient.rootClass {A : ∀ i, Palette k (W i)} {P : Palette k V}
    (hP : Deficient A P) (q : ℕ) : RootClass A q P := by
  refine ⟨∅, by simp, ?_, hP.induce _⟩
  intro t ht i j hi
  simp at hi

@[simp] theorem rootClass_zero_iff {A : ∀ i, Palette k (W i)} {P : Palette k V} :
    RootClass A 0 P ↔ Deficient A P := by
  constructor
  · rintro ⟨R, hR, _, hD⟩
    have he : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hR)
    subst R
    exact hD.precomp ((Hom.refl P).toInduce ((∅ : Finset V)ᶜ) (fun _ => by simp))
  · exact fun h => h.rootClass 0

section Injective
variable [Fintype U] [DecidableEq U]

/-- The root class pulls back through globally injective homomorphisms.
Injectivity prevents a single target root from representing many source colors. -/
theorem RootClass.of_injective_hom {A : ∀ i, Palette k (W i)}
    {P : Palette k V} {Q : Palette k U} (hQ : RootClass A q Q)
    (f : Hom P Q) (hf : Function.Injective f) : RootClass A q P := by
  classical
  obtain ⟨R, hR, hnr, hD⟩ := hQ
  let S : Finset V := Finset.univ.filter (fun v => f v ∈ R)
  have hS (v : V) : v ∈ S ↔ f v ∈ R := by simp [S]
  have hcard : S.card ≤ R.card := by
    let e : S ↪ R :=
      { toFun := fun v => ⟨f v.val, (hS v.val).mp v.property⟩
        inj' := by
          intro a b he
          apply Subtype.ext
          exact hf (congrArg Subtype.val he) }
    simpa using Fintype.card_le_of_embedding e
  refine ⟨S, hcard.trans hR, ?_, ?_⟩
  · intro t ht i j hi he
    exact hnr (f ∘ t) (f.map_tuple t ht) i j ((hS _).mp hi) (congrArg f he)
  · apply hD.precomp (f.induce Sᶜ Rᶜ ?_)
    intro v hv
    simpa [hS v] using hv

theorem rootClass_image_equiv_iff {A : ∀ i, Palette k (W i)}
    (P : Palette k V) (e : V ≃ U) : RootClass A q (P.image e) ↔ RootClass A q P := by
  constructor
  · intro h
    exact h.of_injective_hom (P.toImage e) e.injective
  · intro h
    let f : Hom (P.image e) P :=
      { toFun := e.symm
        map_tuple := by
          intro t ht
          obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
          simpa [Function.comp_def] using hs }
    exact h.of_injective_hom f e.symm.injective

end Injective

theorem RootClass.induce {A : ∀ i, Palette k (W i)} {P : Palette k V}
    (hP : RootClass A q P) (s : Finset V) : RootClass A q (P.induce s) :=
  hP.of_injective_hom (P.induceHom s) Subtype.val_injective

theorem RootClass.of_subset {A : ∀ i, Palette k (W i)} {P Q : Palette k V}
    (hQ : RootClass A q Q) (h : P.tuples ⊆ Q.tuples) : RootClass A q P :=
  hQ.of_injective_hom (homOfSubset h) Function.injective_id

end Finite

section Extensions

/-- The distinguished colors in the explicit extension are its q right summands. -/
def extensionRoots (V : Type u) (q : ℕ) : Finset (V ⊕ Fin q) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

@[simp] theorem mem_extensionRoots (x : V ⊕ Fin q) :
    x ∈ extensionRoots V q ↔ ∃ r, Sum.inr r = x := by
  simp [extensionRoots]

@[simp] theorem inl_not_mem_extensionRoots (v : V) :
    Sum.inl v ∉ extensionRoots V q := by simp

@[simp] theorem inr_mem_extensionRoots (r : Fin q) :
    Sum.inr r ∈ extensionRoots V q := by simp

@[simp] theorem card_extensionRoots : (extensionRoots V q).card = q := by
  simp [extensionRoots]

variable [Fintype V] [DecidableEq V]

/-- After the explicit roots are deleted, every remaining color is a data color. -/
def deletedDataMap (x : ((extensionRoots V q)ᶜ : Finset (V ⊕ Fin q))) : V := by
  rcases x with ⟨x, hx⟩
  cases x with
  | inl v => exact v
  | inr r => exact False.elim (by simp at hx)

@[simp] theorem inl_deletedDataMap (x : ((extensionRoots V q)ᶜ : Finset (V ⊕ Fin q))) :
    Sum.inl (deletedDataMap x) = x.val := by
  rcases x with ⟨x, hx⟩
  cases x with
  | inl v => rfl
  | inr r => simp at hx

/-- The palette left by deleting all explicit roots maps back to the original
data palette, including when that palette has no colors. -/
noncomputable def deletedDataHom (P : Palette k V) (q : ℕ) :
    Hom ((P.rootExtension q).induce (extensionRoots V q)ᶜ) P where
  toFun := deletedDataMap
  map_tuple := by
    intro t ht
    apply (inl_mem_rootExtension_iff P _).mp
    have he : (Sum.inl ∘ (deletedDataMap ∘ t)) = Subtype.val ∘ t := by
      funext i
      exact inl_deletedDataMap (t i)
    rw [he]
    exact mem_induce.mp ht

theorem Deficient.rootExtension {A : ∀ i, Palette k (W i)} {P : Palette k V}
    (hP : Deficient A P) (q : ℕ) : RootClass A q (P.rootExtension q) := by
  refine ⟨extensionRoots V q, by simp, ?_, hP.precomp (deletedDataHom P q)⟩
  intro t ht i j hi he
  obtain ⟨r, hr⟩ := (mem_extensionRoots _).mp hi
  exact rootExtension_distinctRoots P ht i j r hr.symm (he.symm.trans hr.symm)

theorem Deficient.simpleRootExtension {A : ∀ i, Palette k (W i)} {P : Palette k V}
    (hP : Deficient A P) (q : ℕ) : RootClass A q (P.simpleRootExtension q) := by
  apply (hP.rootExtension q).of_subset
  intro t ht
  exact (mem_simpleRootExtension.mp ht).1

end Extensions
end SingletonTransfer.Palette
