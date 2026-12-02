module

public import SingletonTransfer.Palette.Compatibility
public import SingletonTransfer.Palette.OptimalSupport
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm

/-!
# Finite pair-covering extensions

For every uncovered ordered pair of distinct source colors, choose two distinct
tuple positions and add one fresh color in each remaining position. The choices
form a finite type. Every resulting extension covers the source pairs and is
rainbow when the source is rainbow. Pair coverage in a target supplies both a
choice of positions and images for the fresh colors, extending a source map.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v

namespace PairGuard

variable {k : ℕ} {V : Type u}

/-- A source pair occurs if one allowed tuple contains both colors. -/
def Occurs (P : Palette k V) (x y : V) : Prop :=
  ∃ t ∈ P.tuples, ∃ s r : Fin k, t s = x ∧ t r = y

instance [DecidableEq V] (P : Palette k V) (x y : V) : Decidable (Occurs P x y) := by
  unfold Occurs
  infer_instance

/-- Ordered pairs are used to give every missing pair a canonical index type. -/
abbrev UncoveredPair (P : Palette k V) :=
  {p : V × V // p.1 ≠ p.2 ∧ ¬ Occurs P p.1 p.2}

/-- The two positions occupied by the source colors of a guard tuple. -/
abbrev Placement (k : ℕ) := {p : Fin k × Fin k // p.1 ≠ p.2}

abbrev Options (P : Palette k V) := UncoveredPair P → Placement k

abbrev FreePositions (o : Placement k) :=
  {i : Fin k // i ≠ o.val.1 ∧ i ≠ o.val.2}

/-- Fresh colors belonging to different missing pairs are disjoint. -/
abbrev Color (P : Palette k V) (o : Options P) :=
  V ⊕ (Σ p : UncoveredPair P, FreePositions (o p))

instance [Fintype V] [DecidableEq V] (P : Palette k V) : Fintype (UncoveredPair P) := by
  unfold UncoveredPair
  infer_instance

instance [Fintype V] [DecidableEq V] (P : Palette k V) : Fintype (Options P) := by
  unfold Options
  infer_instance

instance [DecidableEq V] (P : Palette k V) (o : Options P) : DecidableEq (Color P o) := by
  unfold Color
  infer_instance

theorem options_nonempty (P : Palette k V) (hk : 2 ≤ k) : Nonempty (Options P) := by
  let s : Fin k := ⟨0, by omega⟩
  let t : Fin k := ⟨1, by omega⟩
  refine ⟨fun _ => ⟨(s, t), ?_⟩⟩
  intro h
  have he := congrArg Fin.val h
  change (0 : ℕ) = 1 at he
  omega

/-- Each missing pair adds exactly the manuscript's `k - 2` fresh colors. -/
theorem card_freePositions (o : Placement k) :
    Fintype.card (FreePositions o) = k - 2 := by
  have hc := Fintype.card_subtype_compl (fun i : Fin k => i = o.val.1 ∨ i = o.val.2)
  rw [Fintype.card_fin, Fintype.card_subtype_eq_or_eq_of_ne o.property] at hc
  simpa only [FreePositions, not_or] using hc

theorem card_color [Fintype V] [DecidableEq V] (P : Palette k V) (o : Options P) :
    Fintype.card (Color P o) =
      Fintype.card V + Fintype.card (UncoveredPair P) * (k - 2) := by
  simp [Color, card_freePositions]

/-- One actual tuple covering the selected source pair. -/
def tuple (P : Palette k V) (o : Options P) (p : UncoveredPair P) :
    Fin k → Color P o := fun i =>
  if hs : i = (o p).val.1 then Sum.inl p.val.1
  else if ht : i = (o p).val.2 then Sum.inl p.val.2
  else Sum.inr ⟨p, ⟨i, hs, ht⟩⟩

@[simp] theorem tuple_left (P : Palette k V) (o : Options P) (p : UncoveredPair P) :
    tuple P o p (o p).val.1 = Sum.inl p.val.1 := by simp [tuple]

@[simp] theorem tuple_right (P : Palette k V) (o : Options P) (p : UncoveredPair P) :
    tuple P o p (o p).val.2 = Sum.inl p.val.2 := by
  simp [tuple, (o p).property.symm]

theorem tuple_injective (P : Palette k V) (o : Options P) (p : UncoveredPair P) :
    Function.Injective (tuple P o p) := by
  classical
  let pos : Color P o → Fin k :=
    Sum.elim (fun x => if x = p.val.1 then (o p).val.1 else (o p).val.2)
      (fun x => x.2.val)
  apply Function.LeftInverse.injective (g := pos)
  intro i
  by_cases hs : i = (o p).val.1
  · subst i
    simp [tuple, pos]
  · by_cases ht : i = (o p).val.2
    · subst i
      simp [tuple, pos, hs, p.property.1.symm]
    · simp [tuple, pos, hs, ht]

section Finite

variable [Fintype V] [DecidableEq V]

/-- Add the selected guard tuple for every uncovered source pair. -/
def palette (P : Palette k V) (o : Options P) : Palette k (Color P o) where
  tuples := (P.image Sum.inl).tuples ∪ Finset.univ.image (tuple P o)

@[simp] theorem mem_palette (P : Palette k V) (o : Options P) (t : Fin k → Color P o) :
    t ∈ (palette P o).tuples ↔
      (∃ s ∈ P.tuples, Sum.inl ∘ s = t) ∨ ∃ p, tuple P o p = t := by
  classical
  simp [palette, mem_image]

/-- The original colors remain distinct in every extension. -/
def inclusion (P : Palette k V) (o : Options P) : Hom P (palette P o) where
  toFun := Sum.inl
  map_tuple := fun t ht => (mem_palette P o _).mpr (Or.inl ⟨t, ht, rfl⟩)

@[simp] theorem inclusion_apply (P : Palette k V) (o : Options P) (x : V) :
    inclusion P o x = Sum.inl x := rfl

theorem inclusion_injective (P : Palette k V) (o : Options P) :
    Function.Injective (inclusion P o) := Sum.inl_injective

theorem rainbow (P : Palette k V) (o : Options P) (hP : P.Rainbow) :
    (palette P o).Rainbow := by
  intro t ht
  rcases (mem_palette P o t).mp ht with ⟨s, hs, rfl⟩ | ⟨p, rfl⟩
  · exact Sum.inl_injective.comp (hP s hs)
  · exact tuple_injective P o p

theorem coversPairs (P : Palette k V) (o : Options P) :
    CoversPairs (palette P o) (inclusion P o) := by
  classical
  intro x y hxy
  by_cases hpair : Occurs P x y
  · obtain ⟨t, ht, s, r, hs, hr⟩ := hpair
    have hsr : s ≠ r := fun he => hxy (hs.symm.trans (he ▸ hr))
    exact ⟨s, r, hsr, Sum.inl ∘ t, (inclusion P o).map_tuple t ht,
      by simp [hs], by simp [hr]⟩
  · let p : UncoveredPair P := ⟨(x, y), hxy, hpair⟩
    exact ⟨(o p).val.1, (o p).val.2, (o p).property, tuple P o p,
      (mem_palette P o _).mpr (Or.inr ⟨p, rfl⟩), tuple_left P o p, tuple_right P o p⟩

/-- Pair-covering target tuples choose a guard option and the images of all
fresh colors. This version does not require the source map to be injective. -/
theorem exists_extension_of_coversPairs {W : Type v} {P : Palette k V}
    {Q : Palette k W} (f : Hom P Q) (hpair : CoversPairs Q f) :
    ∃ o : Options P, ∃ F : Hom (palette P o) Q,
      ∀ x, F (inclusion P o x) = f x := by
  classical
  have hw (p : UncoveredPair P) := hpair p.val.1 p.val.2 p.property.1
  choose s r hsr t ht hs hr using hw
  let o : Options P := fun p => ⟨(s p, r p), hsr p⟩
  let F : Color P o → W := Sum.elim f (fun x => t x.1 x.2.val)
  have htuple (p : UncoveredPair P) : F ∘ tuple P o p = t p := by
    funext i
    by_cases hi : i = s p
    · subst i
      change F (tuple P o p (o p).val.1) = t p (s p)
      rw [tuple_left]
      exact (hs p).symm
    · by_cases hj : i = r p
      · subst i
        change F (tuple P o p (o p).val.2) = t p (r p)
        rw [tuple_right]
        exact (hr p).symm
      · simp [tuple, o, F, hi, hj]
  refine ⟨o, ⟨F, ?_⟩, fun _ => rfl⟩
  intro a ha
  rcases (mem_palette P o a).mp ha with ⟨b, hb, rfl⟩ | ⟨p, rfl⟩
  · exact f.map_tuple b hb
  · rw [htuple]
    exact ht p

/-- An injective source map into a pair-covered target extends through one
of the finitely many guard palettes. -/
theorem exists_extension {W : Type v} [Fintype W] {P : Palette k V}
    {Q : Palette k W} (f : Hom P Q) (hf : Function.Injective f)
    (hQ : PairCoveredOn Q Finset.univ) :
    ∃ o : Options P, ∃ F : Hom (palette P o) Q,
      ∀ x, F (inclusion P o x) = f x := by
  apply exists_extension_of_coversPairs f
  intro x y hxy
  obtain ⟨t, ht, _, ⟨s, hs⟩, r, hr⟩ := hQ (f x) (Finset.mem_univ _)
    (f y) (Finset.mem_univ _) (fun he => hxy (hf he))
  refine ⟨s, r, ?_, t, ht, hs, hr⟩
  intro he
  exact hxy (hf (hs.symm.trans (he ▸ hr)))

/-- In the ordinary version, include every coordinate ordering of each guard
tuple. The fresh color type and the finite option type remain unchanged. -/
def symmetricPalette (P : Palette k V) (o : Options P) :
    Palette k (Color P o) where
  tuples := Finset.univ.biUnion fun σ : Equiv.Perm (Fin k) =>
    (palette P o).tuples.image (fun t => t ∘ σ)

@[simp] theorem mem_symmetricPalette (P : Palette k V) (o : Options P)
    (t : Fin k → Color P o) :
    t ∈ (symmetricPalette P o).tuples ↔
      ∃ σ : Equiv.Perm (Fin k), ∃ s ∈ (palette P o).tuples, s ∘ σ = t := by
  classical
  simp [symmetricPalette]

theorem palette_subset_symmetricPalette (P : Palette k V) (o : Options P) :
    (palette P o).tuples ⊆ (symmetricPalette P o).tuples := by
  intro t ht
  exact (mem_symmetricPalette P o t).mpr ⟨Equiv.refl _, t, ht, rfl⟩

/-- Identity on the color set includes the general guard in its symmetric version. -/
def toSymmetric (P : Palette k V) (o : Options P) :
    Hom (palette P o) (symmetricPalette P o) :=
  homOfSubset (palette_subset_symmetricPalette P o)

@[simp] theorem toSymmetric_apply (P : Palette k V) (o : Options P) (x : Color P o) :
    toSymmetric P o x = x := rfl

def symmetricInclusion (P : Palette k V) (o : Options P) :
    Hom P (symmetricPalette P o) := (toSymmetric P o).comp (inclusion P o)

@[simp] theorem symmetricInclusion_apply (P : Palette k V) (o : Options P) (x : V) :
    symmetricInclusion P o x = Sum.inl x := rfl

theorem symmetricInclusion_injective (P : Palette k V) (o : Options P) :
    Function.Injective (symmetricInclusion P o) := Sum.inl_injective

theorem symmetricPalette_rainbow (P : Palette k V) (o : Options P) (hP : P.Rainbow) :
    (symmetricPalette P o).Rainbow := by
  intro t ht
  obtain ⟨σ, s, hs, rfl⟩ := (mem_symmetricPalette P o t).mp ht
  exact (rainbow P o hP s hs).comp σ.injective

theorem symmetricPalette_symmetric (P : Palette k V) (o : Options P) :
    (symmetricPalette P o).Symmetric := by
  intro τ t ht
  obtain ⟨σ, s, hs, rfl⟩ := (mem_symmetricPalette P o t).mp ht
  exact (mem_symmetricPalette P o _).mpr ⟨τ.trans σ, s, hs, rfl⟩

theorem symmetricPalette_coversPairs (P : Palette k V) (o : Options P) :
    CoversPairs (symmetricPalette P o) (symmetricInclusion P o) :=
  (coversPairs P o).map (toSymmetric P o)

/-- A homomorphism from a guard to a symmetric target preserves all newly
included coordinate orderings. -/
def extendSymmetricHom {W : Type v} {P : Palette k V}
    {Q : Palette k W} {o : Options P} (F : Hom (palette P o) Q)
    (hQ : Q.Symmetric) : Hom (symmetricPalette P o) Q where
  toFun := F
  map_tuple := by
    intro t ht
    obtain ⟨σ, s, hs, rfl⟩ := (mem_symmetricPalette P o t).mp ht
    exact hQ σ (F ∘ s) (F.map_tuple s hs)

@[simp] theorem extendSymmetricHom_apply {W : Type v} {P : Palette k V}
    {Q : Palette k W} {o : Options P} (F : Hom (palette P o) Q)
    (hQ : Q.Symmetric) (x : Color P o) : extendSymmetricHom F hQ x = F x := rfl

theorem exists_symmetric_extension_of_coversPairs {W : Type v} {P : Palette k V}
    {Q : Palette k W} (f : Hom P Q) (hpair : CoversPairs Q f) (hQ : Q.Symmetric) :
    ∃ o : Options P, ∃ F : Hom (symmetricPalette P o) Q,
      ∀ x, F (symmetricInclusion P o x) = f x := by
  obtain ⟨o, F, hF⟩ := exists_extension_of_coversPairs f hpair
  exact ⟨o, extendSymmetricHom F hQ, hF⟩

/-- The same finite family of options serves the ordinary construction. -/
theorem exists_symmetric_extension {W : Type v} [Fintype W] {P : Palette k V}
    {Q : Palette k W} (f : Hom P Q) (hf : Function.Injective f)
    (hpair : PairCoveredOn Q Finset.univ) (hQ : Q.Symmetric) :
    ∃ o : Options P, ∃ F : Hom (symmetricPalette P o) Q,
      ∀ x, F (symmetricInclusion P o x) = f x := by
  obtain ⟨o, F, hF⟩ := exists_extension f hf hpair
  exact ⟨o, extendSymmetricHom F hQ, hF⟩

end Finite

end PairGuard

end SingletonTransfer.Palette
