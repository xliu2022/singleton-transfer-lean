module

public import SingletonTransfer.Palette.RootLabellingPullback

/-!
# Actual configurations forcing a non-data root label

One more forbidden admission than the number of root labels forces the
common distinguished color to be a root, provided all other colors from
different admissions cooccur. The proof uses actual palette maps and the
ordinary finite pigeonhole principle.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

universe u v w z
variable {k q : ℕ} {V : Type u} {U : Type v} {ι : Type w} {W : ι → Type z}

attribute [local instance] Classical.propDecidable

/-- Two colors occur in different positions of one actual allowed tuple. -/
def Cooccurs (P : Palette k V) (x y : V) : Prop :=
  ∃ t ∈ P.tuples, ∃ i j : Fin k, i ≠ j ∧ t i = x ∧ t j = y

theorem Cooccurs.symm {P : Palette k V} {x y : V} (h : P.Cooccurs x y) :
    P.Cooccurs y x := by
  obtain ⟨t, ht, i, j, hij, hi, hj⟩ := h
  exact ⟨t, ht, j, i, Ne.symm hij, hj, hi⟩

theorem Cooccurs.map {P : Palette k V} {Q : Palette k U}
    (f : Hom P Q) {x y : V} (h : P.Cooccurs x y) : Q.Cooccurs (f x) (f y) := by
  obtain ⟨t, ht, i, j, hij, hi, hj⟩ := h
  exact ⟨f ∘ t, f.map_tuple t ht, i, j, hij, congrArg f hi, congrArg f hj⟩

theorem Cooccurs.root_labels_ne {P : Palette k V} {x y : V}
    (h : P.Cooccurs x y) {ρ : V → Option (Fin q)} (hρ : NoRepeatedRootLabels P ρ)
    {r s : Fin q} (hx : ρ x = some r) (hy : ρ y = some s) : r ≠ s := by
  intro hrs
  obtain ⟨t, ht, i, j, hij, hi, hj⟩ := h
  apply hij
  apply hρ t ht i j r
  · exact hi ▸ hx
  · exact hj ▸ (hy.trans (congrArg some hrs.symm))

variable [Fintype V] [Fintype U]

/-- Every valid root labelling gives the distinguished color a root label. -/
def RootForced (A : ∀ i, Palette k (W i)) (q : ℕ) (P : Palette k V) (c : V) : Prop :=
  ∀ ρ : V → Option (Fin q), ValidRootLabelling A P ρ → ρ c ≠ none

theorem RootForced.map {A : ∀ i, Palette k (W i)}
    {P : Palette k V} {Q : Palette k U} {c : V}
    (hc : RootForced A q P c) (f : Hom P Q) : RootForced A q Q (f c) := by
  intro ρ hρ
  exact hc (ρ ∘ f) (hρ.precomp f)

omit [Fintype U] in
/-- A non-deficient source admission must use a root somewhere in every
valid labelling of its target. No source color is silently discarded. -/
theorem exists_root_image_of_not_deficient
    {A : ∀ i, Palette k (W i)} {P : Palette k U} {Q : Palette k V}
    (hP : ¬ Deficient A P) (f : Hom P Q)
    {ρ : V → Option (Fin q)} (hρ : ValidRootLabelling A Q ρ) :
    ∃ x : U, ∃ r : Fin q, ρ (f x) = some r := by
  by_contra hnone
  have hdata : ∀ x, ρ (f x) = none := by
    intro x
    cases hx : ρ (f x) with
    | none => rfl
    | some r => exact (hnone ⟨x, r, hx⟩).elim
  have fdata : Hom P (Q.induce (rootDataColors ρ)) :=
    f.toInduce _ (fun x => (mem_rootDataColors ρ (f x)).mpr (hdata x))
  exact hP (hρ.2.precomp fdata)

omit [Fintype U] in
/-- `q+1` pairwise cross-cooccurring admissions force the shared color
to be a root. If it were data, the admissions would require `q+1` distinct
root labels from `Fin q`. -/
theorem rootForced_of_cross_admissions
    (A : ∀ i, Palette k (W i)) (Q : Palette k V) (c : V)
    {Z : Fin (q + 1) → Type v} (B : ∀ j, Palette k (Z j))
    (hB : ∀ j, ¬ Deficient A (B j)) (f : ∀ j, Hom (B j) Q)
    (hcross : ∀ j l, j ≠ l → ∀ x : Z j, ∀ y : Z l,
      f j x ≠ c → f l y ≠ c → Q.Cooccurs (f j x) (f l y)) :
    RootForced A q Q c := by
  intro ρ hρ hc
  have hroot (j : Fin (q + 1)) : ∃ x : Z j, ∃ r : Fin q, ρ (f j x) = some r :=
    exists_root_image_of_not_deficient (hB j) (f j) hρ
  choose x r hr using hroot
  have hxc (j : Fin (q + 1)) : f j (x j) ≠ c := by
    intro h
    have he := hr j
    rw [h, hc] at he
    cases he
  have hinj : Function.Injective r := by
    intro j l hjl
    by_contra hne
    exact (hcross j l hne (x j) (x l) (hxc j) (hxc l)).root_labels_ne hρ.1
      (hr j) (hr l) hjl
  have hcard := Fintype.card_le_of_injective r hinj
  simp only [Fintype.card_fin] at hcard
  omega

end SingletonTransfer.Palette
