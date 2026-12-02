module

public import SingletonTransfer.Palette.RootWitnesses
public import SingletonTransfer.Palette.RootPatternTestability
public import SingletonTransfer.Palette.BoundedRootLabellingObstruction

/-!
# Gluing bounded label witnesses around common root anchors

Each color has a bounded witness fixing its label relative to the common
anchors. A bounded invalid induced palette can therefore be united with
those witnesses. Any valid local labelling on that union reflects to the
proposed global labels, giving a genuine global root labelling.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u v w
variable {k q : ℕ} {V : Type u} [Fintype V] {ι : Type v} {W : ι → Type w}

attribute [local instance] Classical.propDecidable

/-- Relabelling root names reflects validity even when names merge. -/
theorem validRootLabelling_of_root_map {A : ∀ i, Palette k (W i)}
    {P : Palette k V} (r : Fin q → Fin q) (σ : V → Option (Fin q))
    (h : ValidRootLabelling A P (fun x => Option.map r (σ x))) :
    ValidRootLabelling A P σ := by
  constructor
  · intro t ht i j a hi hj
    apply h.1 t ht i j (r a)
    · change Option.map r (σ (t i)) = some (r a)
      rw [hi]
      rfl
    · change Option.map r (σ (t j)) = some (r a)
      rw [hj]
      rfl
  · have he : rootDataColors (fun x => Option.map r (σ x)) = rootDataColors σ := by
      ext x
      simp only [mem_rootDataColors, Option.map_eq_none_iff]
    have hd := h.2
    rwa [he] at hd

omit [Fintype V] in
theorem exists_validRootOn_of_local {A : ∀ i, Palette 3 (W i)}
    {Q : Palette 3 V} {M : ℕ} (hlocal : LocallyRootLabelled A Q q M)
    (S : Finset V) (hS : S.card ≤ M) :
    ∃ ρ : V → Option (Fin q), ValidRootOn A Q S ρ := by
  obtain ⟨labels, hlabels⟩ := hlocal S hS
  let ρ : V → Option (Fin q) := fun x => if hx : x ∈ S then labels ⟨x, hx⟩ else none
  refine ⟨ρ, ?_⟩
  apply hlabels.pullback (Hom.refl (Q.induce S))
  intro x
  simp only [Hom.refl_apply, ρ, dite_eq_left x.property]

variable [∀ i, Fintype (W i)]

/-- A single bounded union suffices to validate every proposed label. -/
theorem validRootLabelling_of_bounded_anchor_witnesses
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    {H b J M : ℕ} (hH3 : 3 ≤ H) (hH : ∀ i, Fintype.card (W i) ≤ H)
    (Q : Palette 3 V) (hQ : Q.Rainbow) (B : Finset V) (hB : B.card ≤ b)
    (a : Fin q → V) (hanchors : ∀ i, RootForcedOn A q Q B (a i))
    (σ : V → Option (Fin q))
    (hwitness : ∀ x : V, ∃ S : Finset V, S.card ≤ J ∧ x ∈ S ∧
      ∀ ρ : V → Option (Fin q), ValidRootOn A Q (B ∪ S) ρ →
        ρ x = (σ x).bind (fun i => ρ (a i)))
    (hsize : b + H * J ≤ M) (hlocal : LocallyRootLabelled A Q q M) :
    ValidRootLabelling A Q σ := by
  classical
  by_contra hinvalid
  obtain ⟨U, hU, _, _, _, hbad⟩ :=
    exists_bounded_invalid_root_induce A hA hH3 hH Q hQ σ hinvalid
  choose F hFcard hFmem hFforce using hwitness
  let E := B ∪ U.biUnion F
  have hBE : B ⊆ E := Finset.subset_union_left
  have hUE : U ⊆ E := by
    intro x hx
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨x, hx, hFmem x⟩
  have hFE (x : V) (hx : x ∈ U) : B ∪ F x ⊆ E := by
    apply Finset.union_subset hBE
    intro y hy
    exact Finset.mem_union_right B (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)
  have hEcard : E.card ≤ M := by
    have hsum : (∑ x ∈ U, (F x).card) ≤ U.card * J := by
      calc
        _ ≤ ∑ _x ∈ U, J := Finset.sum_le_sum fun x _ => hFcard x
        _ = _ := by simp
    have hcard : E.card ≤ B.card + U.card * J :=
      (Finset.card_union_le B (U.biUnion F)).trans
        (Nat.add_le_add_left ((Finset.card_biUnion_le).trans hsum) _)
    exact hcard.trans ((Nat.add_le_add hB (Nat.mul_le_mul_right J hU)).trans hsize)
  obtain ⟨ρ, hρ⟩ := exists_validRootOn_of_local hlocal E hEcard
  have hex (i : Fin q) : ∃ r : Fin q, ρ (a i) = some r := by
    cases hi : ρ (a i) with
    | none => exact (hanchors i ρ (hρ.mono hBE) hi).elim
    | some r => exact ⟨r, rfl⟩
  choose r hr using hex
  have hmatch (x : V) (hx : x ∈ U) : ρ x = Option.map r (σ x) := by
    rw [hFforce x ρ (hρ.mono (hFE x hx))]
    cases hσ : σ x with
    | none => rfl
    | some i => exact hr i
  have hρU : ValidRootLabelling A (Q.induce U) (fun x => ρ x.val) := hρ.mono hUE
  have hmapped : ValidRootLabelling A (Q.induce U)
      (fun x => Option.map r (σ x.val)) :=
    hρU.pullback (Hom.refl _) (fun x => hmatch x.val x.property)
  exact hbad (validRootLabelling_of_root_map r (fun x : U => σ x.val) hmapped)

end SingletonTransfer.Palette
