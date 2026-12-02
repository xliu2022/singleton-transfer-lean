module

public import SingletonTransfer.Palette.BoundedTransversal
public import SingletonTransfer.Constructions.RootClass
public import Mathlib.Data.Finset.Powerset

/-!
# A bounded induced obstruction to the root-deletion class

For rainbow palettes, failure of the root-class condition means that every
small vertex deletion leaves a forbidden homomorphism. Its entire color image
is a small support, including any isolated source colors. The finite branching
lemma then retains enough supports on at most `h * ∑ j ≤ q, h^j` colors.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u v w
variable {k q h : ℕ} {V : Type u} {ι : Type v} {W : ι → Type w}
variable [Fintype V] [DecidableEq V]

/-- All small induced hosts already receiving a forbidden homomorphism. -/
noncomputable def forbiddenSupports (A : ∀ i, Palette k (W i))
    (P : Palette k V) (h : ℕ) : Finset (Finset V) := by
  classical
  exact Finset.univ.powerset.filter (fun s => s.card ≤ h ∧ ¬ Deficient A (P.induce s))

omit [DecidableEq V] in
@[simp] theorem mem_forbiddenSupports {A : ∀ i, Palette k (W i)}
    {P : Palette k V} {s : Finset V} :
    s ∈ forbiddenSupports A P h ↔ s.card ≤ h ∧ ¬ Deficient A (P.induce s) := by
  classical
  simp [forbiddenSupports]

/-- In a rainbow palette outside the root class, no small set meets all the
small forbidden supports. -/
theorem noTransversal_forbiddenSupports [∀ i, Fintype (W i)]
    (A : ∀ i, Palette k (W i)) (P : Palette k V) (hP : P.Rainbow)
    (hsize : ∀ i, Fintype.card (W i) ≤ h) (hout : ¬ RootClass A q P) :
    BoundedTransversal.NoTransversal (forbiddenSupports A P h) q := by
  intro R hR
  have hD : ¬ Deficient A (P.induce Rᶜ) := by
    intro hD
    exact hout (hP.rootClass_iff.mpr ⟨R, hR, hD⟩)
  obtain ⟨s, hsR, hscard, hsD⟩ := exists_small_subset_not_deficient A P Rᶜ hsize hD
  refine ⟨s, mem_forbiddenSupports.mpr ⟨hscard, hsD⟩, ?_⟩
  apply Finset.disjoint_left.mpr
  intro x hxs hxR
  exact Finset.mem_compl.mp (hsR hxs) hxR

omit [Fintype V] in
/-- A collection of forbidden supports retained inside `B` certifies that its
induced palette cannot be repaired by at most `q` root deletions. -/
theorem not_rootClass_induce_of_witnesses (A : ∀ i, Palette k (W i))
    (P : Palette k V) (B : Finset V)
    (hmiss : ∀ R : Finset V, R.card ≤ q →
      ∃ s : Finset V, s ⊆ B ∧ Disjoint s R ∧ ¬ Deficient A (P.induce s)) :
    ¬ RootClass A q (P.induce B) := by
  classical
  rintro ⟨D, hDcard, _, hD⟩
  let R : Finset V := D.image Subtype.val
  have hRcard : R.card ≤ q := Finset.card_image_le.trans hDcard
  obtain ⟨s, hsB, hsR, hsD⟩ := hmiss R hRcard
  let f : Hom (P.induce s) (P.induce B) := induceMonoHom P hsB
  have hf : ∀ v : s, f v ∈ Dᶜ := by
    intro v
    apply Finset.mem_compl.mpr
    intro hv
    have hval : v.val ∈ R := Finset.mem_image.mpr ⟨f v, hv, rfl⟩
    exact Finset.disjoint_left.mp hsR v.property hval
  exact hsD (hD.precomp (f.toInduce Dᶜ hf))

/-- The paper's bounded induced obstruction: its full color set, not merely
the vertices of its allowed tuples, satisfies the stated bound. -/
theorem exists_bounded_induced_obstruction [∀ i, Fintype (W i)]
    (A : ∀ i, Palette k (W i)) (P : Palette k V) (hP : P.Rainbow)
    (hsize : ∀ i, Fintype.card (W i) ≤ h) (hout : ¬ RootClass A q P) :
    ∃ B : Finset V, B.card ≤ h * ∑ j ∈ Finset.range (q + 1), h ^ j ∧
      ¬ RootClass A q (P.induce B) := by
  have hmiss := noTransversal_forbiddenSupports A P hP hsize hout
  obtain ⟨B, _, hBcard, hBmiss⟩ :=
    BoundedTransversal.exists_bounded_witness h q (forbiddenSupports A P h)
      (fun s hs => (mem_forbiddenSupports.mp hs).1) hmiss
  refine ⟨B, hBcard, not_rootClass_induce_of_witnesses A P B ?_⟩
  intro R hR
  obtain ⟨s, hs, hsB, hsR⟩ := hBmiss R hR
  exact ⟨s, hsB, hsR, (mem_forbiddenSupports.mp hs).2⟩

/-- Membership of a rainbow palette in the root class is determined by its
induced palettes up to the same explicit vertex bound. -/
theorem rootClass_iff_small_induced [∀ i, Fintype (W i)]
    (A : ∀ i, Palette k (W i)) (P : Palette k V) (hP : P.Rainbow)
    (hsize : ∀ i, Fintype.card (W i) ≤ h) :
    RootClass A q P ↔ ∀ B : Finset V,
      B.card ≤ h * ∑ j ∈ Finset.range (q + 1), h ^ j →
        RootClass A q (P.induce B) := by
  constructor
  · intro hroot B _
    exact hroot.induce B
  · intro hsmall
    by_contra hout
    obtain ⟨B, hBcard, hBout⟩ := exists_bounded_induced_obstruction A P hP hsize hout
    exact hBout (hsmall B hBcard)

end SingletonTransfer.Palette
