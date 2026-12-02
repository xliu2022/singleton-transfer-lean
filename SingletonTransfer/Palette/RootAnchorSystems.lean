module

public import SingletonTransfer.Palette.RootWitnesses

/-!
# Common root anchors and finite label witnesses

All sets in these certificates are actual induced color sets. Enlarging a
witness preserves its force, and finitely many neighboring witnesses can
be united to determine a color's label relative to the same anchors.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u v w
variable {q : ℕ} {V : Type u} {ι : Type v} {W : ι → Type w}

attribute [local instance] Classical.propDecidable

structure RootAnchorSystem (A : ∀ i, Palette 3 (W i)) (Q : Palette 3 V) (q : ℕ) where
  base : Finset V
  anchor : Fin q → V
  mem : ∀ i, anchor i ∈ base
  forced : ∀ i, RootForcedOn A q Q base (anchor i)
  cross : ∀ i j, i ≠ j → CooccursOn Q base (anchor i) (anchor j)

def RootAnchorSystem.Fixes {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V}
    (R : RootAnchorSystem A Q q) (S : Finset V) (x : V) (l : Option (Fin q)) : Prop :=
  ∀ ρ : V → Option (Fin q), ValidRootOn A Q (R.base ∪ S) ρ →
    ρ x = l.bind (fun i => ρ (R.anchor i))

theorem RootAnchorSystem.Fixes.mono {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V}
    {R : RootAnchorSystem A Q q} {S T : Finset V} {x : V} {l : Option (Fin q)}
    (h : R.Fixes S x l) (hST : S ⊆ T) : R.Fixes T x l := by
  intro ρ hρ
  exact h ρ (hρ.mono (Finset.union_subset_union_right hST))

theorem exists_root_anchor_system (A : ∀ i, Palette 3 (W i)) (Q : Palette 3 V)
    (a : Fin q → V) {p : ℕ}
    (hpin : ∀ i, ∃ S : Finset V, S.card ≤ p ∧ a i ∈ S ∧ RootForcedOn A q Q S (a i))
    (hcross : ∀ i j, i ≠ j → Q.Cooccurs (a i) (a j)) :
    ∃ R : RootAnchorSystem A Q q,
      R.anchor = a ∧ R.base.card ≤ q * p + 3 * q * q := by
  classical
  choose U hUc hUm hUf using hpin
  have hex (ij : Fin q × Fin q) : ∃ S : Finset V, S.card ≤ 3 ∧
      (ij.1 ≠ ij.2 → CooccursOn Q S (a ij.1) (a ij.2)) := by
    by_cases h : ij.1 = ij.2
    · exact ⟨∅, by simp, fun hn => (hn h).elim⟩
    · obtain ⟨S, hS, _, _, hxy⟩ := (hcross ij.1 ij.2 h).exists_bounded_on
      exact ⟨S, hS, fun _ => hxy⟩
  choose E hEc hEx using hex
  let B := (Finset.univ.biUnion U) ∪ (Finset.univ.biUnion E)
  have hUB (i : Fin q) : U i ⊆ B := by
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  have hEB (ij : Fin q × Fin q) : E ij ⊆ B := by
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ij, Finset.mem_univ _, hx⟩)
  let R : RootAnchorSystem A Q q := {
    base := B
    anchor := a
    mem := fun i => hUB i (hUm i)
    forced := fun i => (hUf i).mono (hUB i)
    cross := fun i j hij => (hEx (i, j) hij).mono (hEB (i, j)) }
  refine ⟨R, rfl, ?_⟩
  have hU : (Finset.univ.biUnion U).card ≤ q * p := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _i : Fin q, p := Finset.sum_le_sum fun i _ => hUc i
      _ = _ := by simp
  have hE : (Finset.univ.biUnion E).card ≤ 3 * q * q := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _ij : Fin q × Fin q, 3 := Finset.sum_le_sum fun ij _ => hEc ij
      _ = _ := by simp [Nat.mul_comm, Nat.mul_assoc]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hU hE)

theorem label_eq_anchor_of_exclusions (ρ : V → Option (Fin q))
    (a : Fin q → V) (r : Fin q → Fin q) (hr : Function.Surjective r)
    (ha : ∀ i, ρ (a i) = some (r i)) {x : V} {i : Fin q}
    (hx : ρ x ≠ none) (hne : ∀ j, j ≠ i → ρ x ≠ ρ (a j)) :
    ρ x = ρ (a i) := by
  cases hxl : ρ x with
  | none => exact (hx hxl).elim
  | some b =>
    obtain ⟨j, hj⟩ := hr b
    have hji : j = i := by
      by_contra hji
      apply hne j hji
      exact hxl.trans ((congrArg some hj.symm).trans (ha j).symm)
    subst j
    exact (congrArg some hj.symm).trans (ha i).symm

theorem label_none_of_exclusions (ρ : V → Option (Fin q))
    (a : Fin q → V) (r : Fin q → Fin q) (hr : Function.Surjective r)
    (ha : ∀ i, ρ (a i) = some (r i)) {x : V}
    (hne : ∀ j, ρ x ≠ ρ (a j)) : ρ x = none := by
  cases hxl : ρ x with
  | none => rfl
  | some b =>
    obtain ⟨j, hj⟩ := hr b
    exact (hne j (hxl.trans ((congrArg some hj.symm).trans (ha j).symm))).elim

/-- Direct adjacency to all other anchors identifies a forced root. -/
theorem RootAnchorSystem.exists_direct_witness
    {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V} (R : RootAnchorSystem A Q q)
    {x : V} {i : Fin q} {p : ℕ}
    (hpin : ∃ U : Finset V, U.card ≤ p ∧ x ∈ U ∧ RootForcedOn A q Q U x)
    (hcross : ∀ j, j ≠ i → Q.Cooccurs x (R.anchor j)) :
    ∃ S : Finset V, S.card ≤ p + 3 * q ∧ x ∈ S ∧ R.Fixes S x (some i) := by
  classical
  obtain ⟨U, hUc, hUm, hUf⟩ := hpin
  have hex (j : Fin q) : ∃ E : Finset V, E.card ≤ 3 ∧
      (j ≠ i → CooccursOn Q E x (R.anchor j)) := by
    by_cases hji : j = i
    · exact ⟨∅, by simp, fun h => (h hji).elim⟩
    · obtain ⟨E, hEc, _, _, hEx⟩ := (hcross j hji).exists_bounded_on
      exact ⟨E, hEc, fun _ => hEx⟩
  choose E hEc hEx using hex
  let S := U ∪ Finset.univ.biUnion E
  have hUS : U ⊆ S := Finset.subset_union_left
  have hES (j : Fin q) : E j ⊆ S := by
    intro y hy
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩)
  refine ⟨S, ?_, hUS hUm, ?_⟩
  · have hE : (Finset.univ.biUnion E).card ≤ 3 * q := by
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _j : Fin q, 3 := Finset.sum_le_sum fun j _ => hEc j
        _ = _ := by simp; omega
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hUc hE)
  · intro ρ hρ
    obtain ⟨r, hr, ha⟩ := root_anchor_labels_bijective A Q R.base R.anchor
      R.forced R.cross (hρ.mono Finset.subset_union_left)
    apply label_eq_anchor_of_excluding_other_anchors hρ R.anchor r hr.2 ha
      (hUf ρ (hρ.mono (hUS.trans Finset.subset_union_right)))
    intro j hji
    exact (hEx j hji).mono ((hES j).trans Finset.subset_union_right)

/-- Neighbor witnesses identify an arbitrary root or data label. -/
theorem RootAnchorSystem.exists_witness_of_neighbors
    {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V} (R : RootAnchorSystem A Q q)
    (x : V) (l : Option (Fin q)) {p K : ℕ}
    (hpin : l ≠ none → ∃ U : Finset V, U.card ≤ p ∧ x ∈ U ∧ RootForcedOn A q Q U x)
    (hneighbor : ∀ j, l ≠ some j → ∃ y : V, ∃ S : Finset V,
      S.card ≤ K ∧ R.Fixes S y (some j) ∧ Q.Cooccurs x y) :
    ∃ F : Finset V, F.card ≤ p + 1 + q * (K + 3) ∧ x ∈ F ∧ R.Fixes F x l := by
  classical
  have hU : ∃ U : Finset V, U.card ≤ p + 1 ∧ x ∈ U ∧
      (l ≠ none → RootForcedOn A q Q U x) := by
    by_cases hl : l = none
    · exact ⟨{x}, by simp, by simp, fun hn => (hn hl).elim⟩
    · obtain ⟨U, hUc, hUm, hUf⟩ := hpin hl
      exact ⟨U, hUc.trans (Nat.le_succ p), hUm, fun _ => hUf⟩
  obtain ⟨U, hUc, hUm, hUf⟩ := hU
  have hex (j : Fin q) : ∃ E : Finset V, E.card ≤ K + 3 ∧
      (l ≠ some j → ∀ ρ : V → Option (Fin q),
        ValidRootOn A Q (R.base ∪ E) ρ → ρ x ≠ ρ (R.anchor j)) := by
    by_cases hlj : l = some j
    · exact ⟨∅, by simp, fun hn => (hn hlj).elim⟩
    · obtain ⟨y, S, hSc, hSf, hxy⟩ := hneighbor j hlj
      obtain ⟨T, hTc, _, _, hTx⟩ := hxy.exists_bounded_on
      refine ⟨S ∪ T, (Finset.card_union_le _ _).trans (Nat.add_le_add hSc hTc), ?_⟩
      intro _ ρ hρ heq
      have hS := hSf ρ (hρ.mono (Finset.union_subset_union_right Finset.subset_union_left))
      have hB := hρ.mono Finset.subset_union_left
      have ha := R.forced j ρ hB
      cases hj : ρ (R.anchor j) with
      | none => exact ha hj
      | some b =>
        have hy : ρ y = some b := hS.trans hj
        have hx : ρ x = some b := heq.trans hj
        exact ((hTx.mono (Finset.subset_union_right.trans Finset.subset_union_right)).root_labels_ne
          hρ hx hy) rfl
  choose E hEc hEx using hex
  let F := U ∪ Finset.univ.biUnion E
  have hUF : U ⊆ F := Finset.subset_union_left
  have hEF (j : Fin q) : E j ⊆ F := by
    intro y hy
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩)
  refine ⟨F, ?_, hUF hUm, ?_⟩
  · have hE : (Finset.univ.biUnion E).card ≤ q * (K + 3) := by
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _j : Fin q, (K + 3) := Finset.sum_le_sum fun j _ => hEc j
        _ = _ := by simp
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hUc hE)
  · intro ρ hρ
    obtain ⟨r, hr, ha⟩ := root_anchor_labels_bijective A Q R.base R.anchor
      R.forced R.cross (hρ.mono Finset.subset_union_left)
    have hne (j : Fin q) (hlj : l ≠ some j) : ρ x ≠ ρ (R.anchor j) :=
      hEx j hlj ρ (hρ.mono (Finset.union_subset_union_right (hEF j)))
    cases hl : l with
    | none =>
      exact label_none_of_exclusions ρ R.anchor r hr.2 ha (fun j => hne j (by simp [hl]))
    | some i =>
      apply label_eq_anchor_of_exclusions ρ R.anchor r hr.2 ha
        (hUf (by simp [hl]) ρ (hρ.mono (hUF.trans Finset.subset_union_right)))
      intro j hji
      exact hne j (by simpa only [hl, ne_eq, Option.some.injEq] using Ne.symm hji)

end SingletonTransfer.Palette
