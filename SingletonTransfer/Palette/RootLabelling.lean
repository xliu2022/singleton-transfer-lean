module

public import SingletonTransfer.Constructions.RootClassRepresentation
public import SingletonTransfer.Palette.FiniteModel
public import Mathlib.Tactic.Push

/-!
# Root labels characterize maps into the root-deletion class

The label `none` denotes a data color; `some r` denotes the distinguished
root `r`. A valid labelling prohibits repeating a root on an allowed tuple
and leaves a deficient induced data palette. Its map to the explicit root
extension keeps each data color distinct, even when there are no data colors.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w z

variable {k q : ℕ} {V : Type u} {U : Type v} {ι : Type w} {W : ι → Type z}

/-- The colors assigned the data label, retaining all isolated data colors. -/
def rootDataColors [Fintype V] (ρ : V → Option (Fin q)) : Finset V :=
  Finset.univ.filter (fun v => ρ v = none)

@[simp] theorem mem_rootDataColors [Fintype V] (ρ : V → Option (Fin q)) (v : V) :
    v ∈ rootDataColors ρ ↔ ρ v = none := by
  simp [rootDataColors]

/-- A distinguished root label cannot occur at two positions of an allowed tuple. -/
def NoRepeatedRootLabels (P : Palette k V) (ρ : V → Option (Fin q)) : Prop :=
  ∀ t ∈ P.tuples, ∀ i j r, ρ (t i) = some r → ρ (t j) = some r → i = j

/-- Failure is witnessed by an actual tuple and two different positions. -/
theorem not_noRepeatedRootLabels_iff (P : Palette k V) (ρ : V → Option (Fin q)) :
    ¬ NoRepeatedRootLabels P ρ ↔
      ∃ t ∈ P.tuples, ∃ i j : Fin k, ∃ r : Fin q,
        i ≠ j ∧ ρ (t i) = some r ∧ ρ (t j) = some r := by
  classical
  constructor
  · intro h
    unfold NoRepeatedRootLabels at h
    push Not at h
    obtain ⟨t, ht, i, j, r, hi, hj, hij⟩ := h
    exact ⟨t, ht, i, j, r, hij, hi, hj⟩
  · rintro ⟨t, ht, i, j, r, hij, hi, hj⟩ h
    exact hij (h t ht i j r hi hj)

section MapToExtension

variable [Fintype V]

/-- Send each labelled color to its root, keeping every data color as itself. -/
def rootLabellingMap (ρ : V → Option (Fin q)) (v : V) : rootDataColors ρ ⊕ Fin q :=
  match hρ : ρ v with
  | none => Sum.inl ⟨v, (mem_rootDataColors ρ v).mpr hρ⟩
  | some r => Sum.inr r

@[simp] theorem rootLabellingMap_eq_inr_iff (ρ : V → Option (Fin q)) (v : V)
    (r : Fin q) : rootLabellingMap ρ v = Sum.inr r ↔ ρ v = some r := by
  unfold rootLabellingMap
  split <;> simp_all

@[simp] theorem rootLabellingMap_data (ρ : V → Option (Fin q)) (v : rootDataColors ρ) :
    rootLabellingMap ρ v.val = Sum.inl v := by
  have hv := (mem_rootDataColors ρ v.val).mp v.property
  unfold rootLabellingMap
  split <;> simp_all

/-- Every labelling with no repeated root gives an actual homomorphism to
the root extension of its induced data palette. -/
def rootLabellingHom (P : Palette k V) (ρ : V → Option (Fin q))
    (hρ : NoRepeatedRootLabels P ρ) :
    Hom P ((P.induce (rootDataColors ρ)).rootExtension q) where
  toFun := rootLabellingMap ρ
  map_tuple := by
    intro t ht
    by_cases hroot : ∃ i r, ρ (t i) = some r
    · apply mem_rootExtension.mpr
      right
      constructor
      · obtain ⟨i, r, hi⟩ := hroot
        exact ⟨i, r, (rootLabellingMap_eq_inr_iff ρ (t i) r).mpr hi⟩
      · intro i j r hi hj
        exact hρ t ht i j r ((rootLabellingMap_eq_inr_iff ρ (t i) r).mp hi)
          ((rootLabellingMap_eq_inr_iff ρ (t j) r).mp hj)
    · have hnone (i : Fin k) : ρ (t i) = none := by
        cases hi : ρ (t i) with
        | none => rfl
        | some r => exact (hroot ⟨i, r, hi⟩).elim
      let s : Fin k → rootDataColors ρ :=
        fun i => ⟨t i, (mem_rootDataColors ρ (t i)).mpr (hnone i)⟩
      apply mem_rootExtension.mpr
      left
      refine ⟨s, mem_induce.mpr ht, ?_⟩
      funext i
      exact (rootLabellingMap_data ρ (s i)).symm

@[simp] theorem rootLabellingHom_apply (P : Palette k V) (ρ : V → Option (Fin q))
    (hρ : NoRepeatedRootLabels P ρ) (v : V) :
    rootLabellingHom P ρ hρ v = rootLabellingMap ρ v := rfl

end MapToExtension

section Pullback

variable [DecidableEq U]

/-- Label an actual set of distinguished colors by any injection into `Fin q`. -/
def rootLabelsOfSet (R : Finset U) (e : R ↪ Fin q) (v : U) : Option (Fin q) :=
  if hv : v ∈ R then some (e ⟨v, hv⟩) else none

@[simp] theorem rootLabelsOfSet_eq_none (R : Finset U) (e : R ↪ Fin q) (v : U) :
    rootLabelsOfSet R e v = none ↔ v ∉ R := by
  by_cases hv : v ∈ R <;> simp [rootLabelsOfSet, hv]

theorem rootLabelsOfSet_eq_some_iff (R : Finset U) (e : R ↪ Fin q) (v : U) (r : Fin q) :
    rootLabelsOfSet R e v = some r ↔ ∃ hv : v ∈ R, e ⟨v, hv⟩ = r := by
  by_cases hv : v ∈ R <;> simp [rootLabelsOfSet, hv]

/-- Pulling root labels back along a homomorphism preserves the no-repeat condition. -/
theorem NoRepeatedRoots.pullback_rootLabels {P : Palette k V} {T : Palette k U}
    {R : Finset U} (hT : NoRepeatedRoots T R) (f : Hom P T) (e : R ↪ Fin q) :
    NoRepeatedRootLabels P (rootLabelsOfSet R e ∘ f) := by
  intro t ht i j r hi hj
  obtain ⟨hir, hi⟩ := (rootLabelsOfSet_eq_some_iff R e (f (t i)) r).mp hi
  obtain ⟨hjr, hj⟩ := (rootLabelsOfSet_eq_some_iff R e (f (t j)) r).mp hj
  have he : f (t i) = f (t j) :=
    congrArg Subtype.val (e.injective (hi.trans hj.symm))
  exact hT (f ∘ t) (f.map_tuple t ht) i j hir he

variable [Fintype V] [Fintype U]

/-- The induced data colors of a pulled-back labelling map to the deleted
data palette of the target, without any nonemptiness requirement. -/
noncomputable def rootLabellingDataHom {P : Palette k V} {T : Palette k U}
    (f : Hom P T) (R : Finset U) (e : R ↪ Fin q) :
    Hom (P.induce (rootDataColors (rootLabelsOfSet R e ∘ f))) (T.induce Rᶜ) :=
  f.induce _ _ (fun v hv => Finset.mem_compl.mpr
    ((rootLabelsOfSet_eq_none R e (f v)).mp ((mem_rootDataColors _ v).mp hv)))

/-- Every map into the literal root class supplies a root labelling of the source. -/
theorem Hom.exists_rootLabelling {A : ∀ i, Palette k (W i)}
    {P : Palette k V} {T : Palette k U} (f : Hom P T) (hT : RootClass A q T) :
    ∃ ρ : V → Option (Fin q), NoRepeatedRootLabels P ρ ∧
      Deficient A (P.induce (rootDataColors ρ)) := by
  obtain ⟨R, hR, hnr, hD⟩ := hT
  let e := rootLabel R hR
  exact ⟨rootLabelsOfSet R e ∘ f, hnr.pullback_rootLabels f e,
    hD.precomp (rootLabellingDataHom f R e)⟩

end Pullback

section Criterion

variable [Fintype V] [DecidableEq V]

/-- The root-labelling criterion, with all finite targets represented on their
canonical finite color types. The constructed target is the data root extension. -/
theorem exists_rootClass_hom_iff_rootLabelling (A : ∀ i, Palette k (W i)) (P : Palette k V) :
    (∃ T : FinitePalette k, RootClass A q T.palette ∧ Nonempty (Hom P T.palette)) ↔
      ∃ ρ : V → Option (Fin q), NoRepeatedRootLabels P ρ ∧
        Deficient A (P.induce (rootDataColors ρ)) := by
  constructor
  · rintro ⟨T, hT, ⟨f⟩⟩
    exact f.exists_rootLabelling hT
  · rintro ⟨ρ, hρ, hD⟩
    let T := (P.induce (rootDataColors ρ)).rootExtension q
    let e := Fintype.equivFin (rootDataColors ρ ⊕ Fin q)
    refine ⟨T.finiteModel, ?_, ⟨(T.toImage e).comp (rootLabellingHom P ρ hρ)⟩⟩
    exact (rootClass_image_equiv_iff T e).mpr (hD.rootExtension q)

/-- If the source maps to no root-class target, every labelling has an actual
repeated-root tuple or a non-deficient induced data palette. -/
theorem rootLabelling_obstruction (A : ∀ i, Palette k (W i)) (P : Palette k V)
    (hP : ∀ T : FinitePalette k, RootClass A q T.palette → ¬ Nonempty (Hom P T.palette))
    (ρ : V → Option (Fin q)) :
    (∃ t ∈ P.tuples, ∃ i j : Fin k, ∃ r : Fin q,
      i ≠ j ∧ ρ (t i) = some r ∧ ρ (t j) = some r) ∨
      ¬ Deficient A (P.induce (rootDataColors ρ)) := by
  classical
  by_cases hρ : NoRepeatedRootLabels P ρ
  · right
    intro hD
    obtain ⟨T, hT, hf⟩ := (exists_rootClass_hom_iff_rootLabelling A P).mpr ⟨ρ, hρ, hD⟩
    exact hP T hT hf
  · exact Or.inl ((not_noRepeatedRootLabels_iff P ρ).mp hρ)

/-- The non-deficient alternative supplies an actual forbidden-family homomorphism. -/
theorem rootLabelling_forbidden_obstruction (A : ∀ i, Palette k (W i)) (P : Palette k V)
    (hP : ∀ T : FinitePalette k, RootClass A q T.palette → ¬ Nonempty (Hom P T.palette))
    (ρ : V → Option (Fin q)) :
    (∃ t ∈ P.tuples, ∃ i j : Fin k, ∃ r : Fin q,
      i ≠ j ∧ ρ (t i) = some r ∧ ρ (t j) = some r) ∨
      ∃ b, Nonempty (Hom (A b) (P.induce (rootDataColors ρ))) := by
  rcases rootLabelling_obstruction A P hP ρ with hrepeated | hD
  · exact Or.inl hrepeated
  · exact Or.inr (not_deficient_iff.mp hD)

end Criterion

end SingletonTransfer.Palette
