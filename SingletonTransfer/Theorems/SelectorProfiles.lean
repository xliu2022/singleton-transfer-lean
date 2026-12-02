module

public import SingletonTransfer.Palette.CliqueCompletion
public import SingletonTransfer.Palette.SelectorGeometry

/-!
# Recovering one factor from good cofactor profiles

Each source color collects the target roots seen along the chosen profiles.
Disjointness of these root sets bounds the number of colors that must be
deleted. A forbidden homomorphism on the remaining colors would map into the
root-free target by assigning distinct profiles to its colors.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w x y z

section RootPullback

variable {k q : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
variable {W : Type v} [Fintype W] [DecidableEq W]
variable {α : Type w} {C : α → Type x}

/-- A homomorphism pulls the root class back when no target root represents
two different source colors. -/
theorem rootClass_of_root_separating_hom {P : Palette k V} {T : Palette k W}
    {A : ∀ a, Palette k (C a)} {R : Finset W}
    (hR : NoRepeatedRoots T R) (hcard : R.card ≤ q)
    (hdef : Deficient A (T.induce Rᶜ)) (f : Hom P T)
    (hsep : ∀ a b, a ≠ b → f a ∈ R → f a ≠ f b) : RootClass A q P := by
  classical
  let S : Finset V := Finset.univ.filter (fun a => f a ∈ R)
  have hS (a : V) : a ∈ S ↔ f a ∈ R := by simp [S]
  have hcardS : S.card ≤ R.card := by
    let e : S ↪ R :=
      { toFun := fun a => ⟨f a.val, (hS a.val).mp a.property⟩
        inj' := by
          intro a b he
          apply Subtype.ext
          by_contra hab
          exact hsep a.val b.val hab ((hS _).mp a.property)
            (congrArg Subtype.val he) }
    simpa using Fintype.card_le_of_embedding e
  refine ⟨S, hcardS.trans hcard, ?_, ?_⟩
  · intro t ht s u hs he
    exact hR (f ∘ t) (f.map_tuple t ht) s u ((hS _).mp hs) (congrArg f he)
  · apply hdef.precomp (f.induce Sᶜ Rᶜ ?_)
    intro a ha
    simpa [hS a] using ha

/-- The one-factor selector follows directly from pair coverage in the ambient
palette. No clique sampling or assumptions on the forbidden family are needed. -/
theorem rootClass_of_pair_covered_hom {U : Type y}
    {P : Palette k V} {E : Palette k U} {T : Palette k W}
    {A : ∀ a, Palette k (C a)} (f : Hom P E) (φ : Hom E T)
    (hpair : CoversPairs E f) {R : Finset W} (hR : NoRepeatedRoots T R)
    (hcard : R.card ≤ q) (hdef : Deficient A (T.induce Rᶜ)) :
    RootClass A q P := by
  apply rootClass_of_root_separating_hom hR hcard hdef (φ.comp f)
  intro a b hab ha he
  obtain ⟨s, t, hst, v, hv, hvs, hvt⟩ := hpair a b hab
  apply hst
  apply hR (φ ∘ v) (φ.map_tuple v hv) s t
  · simpa only [Function.comp_apply, hvs, Hom.comp_apply] using ha
  · simpa only [Function.comp_apply, hvs, hvt, Hom.comp_apply] using he

end RootPullback

section ProfileMap

variable {k h q : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
variable {W : Type v} [Fintype W] [DecidableEq W]
variable {α : Type w} {C : α → Type x} [∀ a, Fintype (C a)]

/-- A profile map whose root images separate source colors and which preserves
tuples along distinct profiles witnesses membership in the root class. -/
theorem rootClass_of_profile_map {P : Palette k V} {T : Palette k W}
    {A : ∀ a, Palette k (C a)} (hP : P.Rainbow)
    (hA : ∀ a, (A a).Rainbow) (hsize : ∀ a, Fintype.card (C a) ≤ h)
    {R : Finset W} (hcard : R.card ≤ q) (hdef : Deficient A (T.induce Rᶜ))
    (ψ : V → Fin h → W)
    (hsep : ∀ a b, a ≠ b → ∀ l m, ψ a l ∈ R → ψ a l ≠ ψ b m)
    (hmap : ∀ t ∈ P.tuples, ∀ e : Fin k ↪ Fin h,
      (fun s => ψ (t s) (e s)) ∈ T.tuples) :
    RootClass A q P := by
  classical
  let S : Finset V := Finset.univ.filter (fun a => ∃ l, ψ a l ∈ R)
  have hS (a : V) : a ∈ S ↔ ∃ l, ψ a l ∈ R := by simp [S]
  have hchoose : ∀ a : S, ∃ l, ψ a.val l ∈ R :=
    fun a => (hS a.val).mp a.property
  choose l hl using hchoose
  have hcardS : S.card ≤ R.card := by
    let e : S ↪ R :=
      { toFun := fun a => ⟨ψ a.val (l a), hl a⟩
        inj' := by
          intro a b he
          apply Subtype.ext
          by_contra hab
          exact hsep a.val b.val hab (l a) (l b) (hl a) (congrArg Subtype.val he) }
    simpa using Fintype.card_le_of_embedding e
  apply hP.rootClass_iff.mpr
  refine ⟨S, hcardS.trans hcard, ?_⟩
  intro a ⟨g⟩
  obtain ⟨e⟩ : Nonempty (C a ↪ Fin h) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hsize a)
  let F : C a → W := fun c => ψ (g c).val (e c)
  let g' : Hom (A a) T :=
    { toFun := F
      map_tuple := by
        intro t ht
        let t' : Fin k → V := fun s => (g (t s)).val
        have ht' : t' ∈ P.tuples := mem_induce.mp (g.map_tuple t ht)
        let e' : Fin k ↪ Fin h :=
          ⟨fun s => e (t s), e.injective.comp (hA a t ht)⟩
        exact hmap t' ht' e' }
  have hrootfree (c : C a) : g' c ∈ Rᶜ := by
    apply Finset.mem_compl.mpr
    intro hc
    have hg : (g c).val ∉ S := Finset.mem_compl.mp (g c).property
    exact hg ((hS _).mpr ⟨e c, hc⟩)
  exact hdef a ⟨g'.toInduce Rᶜ hrootfree⟩

end ProfileMap

section ProductProfiles

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type v} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {U : ι → Type w} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
variable {W : Type x} [Fintype W] [DecidableEq W]
variable {α : Type y} {C : α → Type z} [∀ a, Fintype (C a)]
variable {k h q : ℕ}

/-- Good lines through complete cofactor profiles recover the root-class
property of the remaining factor. Every source color, including colors of
weight zero, participates in the line condition. -/
theorem rootClass_of_clique_profiles
    {P : ∀ i, Palette k (V i)} {E : ∀ i, Palette k (U i)} {T : Palette k W}
    {A : ∀ a, Palette k (C a)} (f : ∀ i, Hom (P i) (E i))
    (φ : Hom (pi E) T) (j : ι) (hP : (P j).Rainbow)
    (hpair : CoversPairs (E j) (f j)) (hkh : k ≤ h)
    (hA : ∀ a, (A a).Rainbow) (hsize : ∀ a, Fintype.card (C a) ≤ h)
    {R : Finset W} (hR : NoRepeatedRoots T R) (hcard : R.card ≤ q)
    (hdef : Deficient A (T.induce Rᶜ))
    (w : Fin h → ∀ i : {i // i ≠ j}, V i)
    (hw : ∀ i : {i // i ≠ j}, IsCompleteTuple (P i) (fun l => w l i))
    (hgood : ∀ l a b, a ≠ b →
      φ (fun i => f i ((Equiv.piSplitAt j V).symm (a, w l) i)) ∈ R →
      φ (fun i => f i ((Equiv.piSplitAt j V).symm (a, w l) i)) ≠
      φ (fun i => f i ((Equiv.piSplitAt j V).symm (b, w l) i))) :
    RootClass A q (P j) := by
  classical
  let ψ : V j → Fin h → W := fun a l =>
    φ (fun i => f i ((Equiv.piSplitAt j V).symm (a, w l) i))
  apply rootClass_of_profile_map hP hA hsize hcard hdef ψ
  · intro a b hab l m hl
    by_cases hlm : l = m
    · subst m
      exact hgood l a b hab hl
    · apply root_ne_of_pair_covered φ hR (fun i => f i) j hpair ?_ ?_ hl
      · simpa [Equiv.piSplitAt] using hab
      · intro i hi
        have hc := (hw ⟨i, hi⟩).compatible hkh hlm
        simpa [Equiv.piSplitAt, hi] using hc.map (f i)
  · intro t ht e
    let b : Fin k → ∀ i, U i := fun s i =>
      f i ((Equiv.piSplitAt j V).symm (t s, w (e s)) i)
    have hb : b ∈ (pi E).tuples := by
      apply mem_pi.mpr
      intro i
      by_cases hi : i = j
      · subst i
        simpa [b, Equiv.piSplitAt, Function.comp_def] using (f j).map_tuple t ht
      · simpa [b, Equiv.piSplitAt, hi, Function.comp_def] using
          (f i).map_tuple _ (hw ⟨i, hi⟩ e)
    exact φ.map_tuple b hb

end ProductProfiles

end SingletonTransfer.Palette
