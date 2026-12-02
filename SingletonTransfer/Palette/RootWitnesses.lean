module

public import SingletonTransfer.Palette.RootForcing

/-!
# Bounded induced witnesses with ambient root labels

Writing local labels on the ambient color type removes repeated subtype
transport when witnesses are united. The local validity condition still
means validity on the actual induced palette.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

universe u v w
variable {k q : ℕ} {V : Type u} {ι : Type v} {W : ι → Type w}

attribute [local instance] Classical.propDecidable

def ValidRootOn (A : ∀ i, Palette k (W i)) (P : Palette k V)
    (S : Finset V) (ρ : V → Option (Fin q)) : Prop :=
  ValidRootLabelling A (P.induce S) (fun x => ρ x.val)

theorem ValidRootOn.mono {A : ∀ i, Palette k (W i)} {P : Palette k V}
    {S T : Finset V} {ρ : V → Option (Fin q)} (hρ : ValidRootOn A P T ρ)
    (hST : S ⊆ T) : ValidRootOn A P S ρ :=
  hρ.precomp (P.induceMonoHom hST)

def RootForcedOn (A : ∀ i, Palette k (W i)) (q : ℕ) (P : Palette k V)
    (S : Finset V) (x : V) : Prop :=
  ∀ ρ : V → Option (Fin q), ValidRootOn A P S ρ → ρ x ≠ none

theorem RootForcedOn.mono {A : ∀ i, Palette k (W i)} {P : Palette k V}
    {S T : Finset V} {x : V} (h : RootForcedOn A q P S x) (hST : S ⊆ T) :
    RootForcedOn A q P T x := fun ρ hρ => h ρ (hρ.mono hST)

theorem rootForcedOn_of_induced {A : ∀ i, Palette k (W i)} {P : Palette k V}
    {S : Finset V} {x : V} (hx : x ∈ S)
    (h : RootForced A q (P.induce S) ⟨x, hx⟩) : RootForcedOn A q P S x := by
  intro ρ hρ
  exact h (fun y => ρ y.val) hρ

/-- A particular cooccurrence is retained entirely inside the witness. -/
def CooccursOn (P : Palette k V) (S : Finset V) (x y : V) : Prop :=
  ∃ t ∈ P.tuples, (∀ i, t i ∈ S) ∧
    ∃ i j : Fin k, i ≠ j ∧ t i = x ∧ t j = y

theorem CooccursOn.mono {P : Palette k V} {S T : Finset V} {x y : V}
    (h : CooccursOn P S x y) (hST : S ⊆ T) : CooccursOn P T x y := by
  obtain ⟨t, ht, hmem, hxy⟩ := h
  exact ⟨t, ht, (fun i => hST (hmem i)), hxy⟩

theorem CooccursOn.symm {P : Palette k V} {S : Finset V} {x y : V}
    (h : CooccursOn P S x y) : CooccursOn P S y x := by
  obtain ⟨t, ht, hmem, i, j, hij, hi, hj⟩ := h
  exact ⟨t, ht, hmem, j, i, Ne.symm hij, hj, hi⟩

theorem CooccursOn.cooccurs {P : Palette k V} {S : Finset V} {x y : V}
    (h : CooccursOn P S x y) : P.Cooccurs x y := by
  obtain ⟨t, ht, _, hxy⟩ := h
  exact ⟨t, ht, hxy⟩

theorem Cooccurs.exists_bounded_on {P : Palette k V} {x y : V} (h : P.Cooccurs x y) :
    ∃ S : Finset V, S.card ≤ k ∧ x ∈ S ∧ y ∈ S ∧ CooccursOn P S x y := by
  obtain ⟨t, ht, i, j, hij, hi, hj⟩ := h
  let S := Finset.univ.image t
  have hmem (l : Fin k) : t l ∈ S :=
    Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
  have hcard : S.card ≤ k := Finset.card_image_le.trans_eq (by simp)
  exact ⟨S, hcard, hi ▸ hmem i, hj ▸ hmem j, t, ht, hmem, i, j, hij, hi, hj⟩

theorem CooccursOn.root_labels_ne {A : ∀ i, Palette k (W i)}
    {P : Palette k V} {S : Finset V} {x y : V} (h : CooccursOn P S x y)
    {ρ : V → Option (Fin q)} (hρ : ValidRootOn A P S ρ)
    {i j : Fin q} (hx : ρ x = some i) (hy : ρ y = some j) : i ≠ j := by
  obtain ⟨t, ht, hmem, a, b, hab, ha, hb⟩ := h
  let t' : Fin k → S := fun l => ⟨t l, hmem l⟩
  have ht' : t' ∈ (P.induce S).tuples := mem_induce.mpr ht
  intro hij
  apply hab
  apply hρ.1 t' ht' a b i
  · change ρ (t a) = some i
    rw [ha]
    exact hx
  · change ρ (t b) = some i
    rw [hb]
    exact hy.trans (congrArg some hij.symm)

/-- Root-forced pairwise cooccurring anchors use all `q` root labels. -/
theorem root_anchor_labels_bijective (A : ∀ i, Palette k (W i))
    (P : Palette k V) (B : Finset V) (a : Fin q → V)
    (hforce : ∀ i, RootForcedOn A q P B (a i))
    (hcross : ∀ i j, i ≠ j → CooccursOn P B (a i) (a j))
    {ρ : V → Option (Fin q)} (hρ : ValidRootOn A P B ρ) :
    ∃ r : Fin q → Fin q, Function.Bijective r ∧ ∀ i, ρ (a i) = some (r i) := by
  have hex (i : Fin q) : ∃ j : Fin q, ρ (a i) = some j := by
    cases h : ρ (a i) with
    | none => exact (hforce i ρ hρ h).elim
    | some j => exact ⟨j, rfl⟩
  choose r hr using hex
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    exact (hcross i j hne).root_labels_ne hρ (hr i) (hr j) hij
  exact ⟨r, ⟨hinj, Finite.surjective_of_injective hinj⟩, hr⟩

theorem label_eq_anchor_of_excluding_other_anchors
    {A : ∀ i, Palette k (W i)} {P : Palette k V} {S : Finset V}
    {ρ : V → Option (Fin q)} (hρ : ValidRootOn A P S ρ)
    (a : Fin q → V) (r : Fin q → Fin q) (hr : Function.Surjective r)
    (ha : ∀ i, ρ (a i) = some (r i)) {x : V} {i : Fin q}
    (hx : ρ x ≠ none) (hcross : ∀ j, j ≠ i → CooccursOn P S x (a j)) :
    ρ x = ρ (a i) := by
  cases hxl : ρ x with
  | none => exact (hx hxl).elim
  | some b =>
    obtain ⟨j, hj⟩ := hr b
    have hji : j = i := by
      by_contra hne
      exact (hcross j hne).root_labels_ne hρ hxl (ha j) hj.symm
    subst j
    exact (congrArg some hj.symm).trans (ha i).symm

theorem label_none_of_all_anchor_neighbors
    {A : ∀ i, Palette k (W i)} {P : Palette k V} {S : Finset V}
    {ρ : V → Option (Fin q)} (hρ : ValidRootOn A P S ρ)
    (a : Fin q → V) (r : Fin q → Fin q) (hr : Function.Surjective r)
    (ha : ∀ i, ρ (a i) = some (r i)) {x : V}
    (hcross : ∀ j, CooccursOn P S x (a j)) : ρ x = none := by
  cases hxl : ρ x with
  | none => rfl
  | some b =>
    obtain ⟨j, hj⟩ := hr b
    exact ((hcross j).root_labels_ne hρ hxl (ha j) hj.symm).elim

end SingletonTransfer.Palette
