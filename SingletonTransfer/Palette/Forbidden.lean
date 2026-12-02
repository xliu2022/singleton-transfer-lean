module

public import SingletonTransfer.Palette.Induced
public import SingletonTransfer.Palette.Blowup

/-!
# Deficiency for an indexed forbidden family

A palette is deficient precisely when no forbidden member maps to it. The
family and its members retain all colors, including isolated ones.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w z
variable {k : ℕ} {ι : Type u} {W : ι → Type v} {V : Type w} {U : Type z}

/-- No member of the forbidden family has a color homomorphism into the host. -/
def Deficient (A : ∀ i, Palette k (W i)) (P : Palette k V) : Prop :=
  ∀ i, P.HomFree (A i)

theorem not_deficient_iff {A : ∀ i, Palette k (W i)} {P : Palette k V} :
    ¬ Deficient A P ↔ ∃ i, Nonempty (Hom (A i) P) := by
  classical
  simp only [Deficient, HomFree, not_forall, not_not]

theorem Deficient.precomp {A : ∀ i, Palette k (W i)}
    {P : Palette k V} {Q : Palette k U} (hQ : Deficient A Q) (f : Hom P Q) :
    Deficient A P := fun i => (hQ i).precomp f

theorem deficient_iff_of_homs (A : ∀ i, Palette k (W i))
    {P : Palette k V} {Q : Palette k U} (f : Hom P Q) (g : Hom Q P) :
    Deficient A P ↔ Deficient A Q :=
  ⟨fun h => h.precomp g, fun h => h.precomp f⟩

theorem Deficient.of_subset {A : ∀ i, Palette k (W i)} {P Q : Palette k V}
    (hQ : Deficient A Q) (hPQ : P.tuples ⊆ Q.tuples) : Deficient A P :=
  hQ.precomp (homOfSubset hPQ)

theorem Deficient.induce {A : ∀ i, Palette k (W i)} {P : Palette k V}
    (hP : Deficient A P) (s : Finset V) : Deficient A (P.induce s) :=
  hP.precomp (induceHom P s)

theorem Deficient.induceMono {A : ∀ i, Palette k (W i)} {P : Palette k V}
    {s t : Finset V} (hP : Deficient A (P.induce t)) (hst : s ⊆ t) :
    Deficient A (P.induce s) := hP.precomp (induceMonoHom P hst)

theorem Deficient.clone [Fintype U] {A : ∀ i, Palette k (W i)} {P : Palette k V}
    (hP : Deficient A P) (f : U → V) : Deficient A (P.clone f) :=
  hP.precomp (cloneProjection P f)

theorem deficient_clone_iff [Fintype U] (A : ∀ i, Palette k (W i)) (P : Palette k V)
    {f : U → V} (hf : Function.Surjective f) : Deficient A (P.clone f) ↔ Deficient A P :=
  deficient_iff_of_homs A (cloneProjection P f) (cloneSection P hf)

theorem Deficient.blowup [Fintype V] {A : ∀ i, Palette k (W i)} {P : Palette k V}
    (hP : Deficient A P) (L : ℕ) : Deficient A (P.blowup L) :=
  hP.clone Prod.fst

theorem deficient_blowup_iff [Fintype V] (A : ∀ i, Palette k (W i)) (P : Palette k V)
    {L : ℕ} (hL : 0 < L) : Deficient A (P.blowup L) ↔ Deficient A P := by
  constructor
  · intro h i
    exact (homFree_blowup_iff P (A i) hL).mp (h i)
  · exact fun h => h.blowup L

theorem deficient_image_equiv [DecidableEq U] (A : ∀ i, Palette k (W i))
    (P : Palette k V) (e : V ≃ U) : Deficient A (P.image e) ↔ Deficient A P :=
  deficient_iff_of_homs A (imageEquivBack P e) (P.toImage e)

theorem deficient_empty (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) : Deficient A (empty k V) := by
  intro i ⟨f⟩
  obtain ⟨t, ht⟩ := hA i
  have h := f.map_tuple t ht
  simp at h

theorem Deficient.addIsolated [Nonempty V] {A : ∀ i, Palette k (W i)}
    {P : Palette k V} (hP : Deficient A P) : Deficient A P.addIsolated :=
  hP.precomp (foldIsolatedHom P (Classical.choice ‹Nonempty V›))

/-- Positive arity ensures that an empty color type has no allowed tuple. -/
theorem tuples_eq_empty_of_isEmpty [IsEmpty V] (P : Palette k V) (hk : 0 < k) :
    P.tuples = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  exact isEmptyElim (t ⟨0, hk⟩)

/-- Adding an isolated color also handles the empty data case, provided every
forbidden member has an allowed tuple and the arity is positive. -/
theorem deficient_addIsolated_iff (A : ∀ i, Palette k (W i)) (P : Palette k V)
    (hk : 0 < k) (hA : ∀ i, (A i).tuples.Nonempty) :
    Deficient A P.addIsolated ↔ Deficient A P := by
  constructor
  · intro h
    exact h.precomp (addIsolatedHom P)
  · intro h
    cases isEmpty_or_nonempty V with
    | inl hv =>
      let : IsEmpty V := hv
      have hp : P.addIsolated = empty k (V ⊕ Unit) := by
        have he : P.addIsolated.tuples = ∅ := by
          classical
          simp [addIsolated, image, tuples_eq_empty_of_isEmpty P hk]
        exact congrArg Palette.mk he
      rw [hp]
      exact deficient_empty A hA
    | inr hv =>
      let : Nonempty V := hv
      exact h.addIsolated

/-- Non-deficiency is already witnessed on at most the number of colors of
one forbidden member. The whole hom-image is retained, including isolates. -/
theorem exists_small_induced_not_deficient [∀ i, Fintype (W i)]
    (A : ∀ i, Palette k (W i)) (P : Palette k V) {h : ℕ}
    (hsize : ∀ i, Fintype.card (W i) ≤ h) (hP : ¬ Deficient A P) :
    ∃ s : Finset V, s.card ≤ h ∧ ¬ Deficient A (P.induce s) := by
  obtain ⟨i, ⟨f⟩⟩ := not_deficient_iff.mp hP
  refine ⟨f.colorImage, f.card_colorImage_le.trans (hsize i), ?_⟩
  intro hD
  exact hD i ⟨f.toColorImage⟩

/-- A small witness can be chosen inside any prescribed induced host. -/
theorem exists_small_subset_not_deficient [∀ i, Fintype (W i)]
    (A : ∀ i, Palette k (W i)) (P : Palette k V) (U : Finset V) {h : ℕ}
    (hsize : ∀ i, Fintype.card (W i) ≤ h) (hU : ¬ Deficient A (P.induce U)) :
    ∃ s : Finset V, s ⊆ U ∧ s.card ≤ h ∧ ¬ Deficient A (P.induce s) := by
  obtain ⟨i, ⟨f⟩⟩ := not_deficient_iff.mp hU
  let g : Hom (A i) P := (induceHom P U).comp f
  refine ⟨g.colorImage, ?_, g.card_colorImage_le.trans (hsize i), ?_⟩
  · intro v hv
    obtain ⟨x, rfl⟩ := g.mem_colorImage v |>.mp hv
    exact (f x).property
  · intro hD
    exact hD i ⟨g.toColorImage⟩

end SingletonTransfer.Palette
