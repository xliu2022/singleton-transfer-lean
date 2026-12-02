module

public import SingletonTransfer.Palette.RootForcing
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Bounded forcing witnesses from finitely many actual admissions

The witness keeps the distinguished color and the actual images of all
sample positions. Its cardinality is therefore bounded before the ambient
palette is supplied. Cross tuples are retained literally in the induced
palette, so the pigeonhole forcing argument applies to every valid local
root labelling.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u v w
variable {V : Type u} [Fintype V] {ι : Type v} {W : ι → Type w} {q m : ℕ}

attribute [local instance] Classical.propDecidable

omit [Fintype V] in
theorem exists_bounded_root_forcing_of_cross_admissions
    (A : ∀ i, Palette 3 (W i)) (Q : Palette 3 V) (c : V)
    (B : Fin (q + 1) → Palette 3 (Fin m)) (hB : ∀ j, ¬ Deficient A (B j))
    (f : ∀ j, Hom (B j) Q)
    (hcross : ∀ j l, j ≠ l → ∀ x y : Fin m,
      f j x ≠ c → f l y ≠ c → ![c, f j x, f l y] ∈ Q.tuples) :
    ∃ U : Finset V, U.card ≤ 1 + (q + 1) * m ∧ ∃ hc : c ∈ U,
      RootForced A q (Q.induce U) ⟨c, hc⟩ := by
  let images : Finset V := Finset.univ.biUnion fun j : Fin (q + 1) =>
    Finset.univ.image (f j)
  let U := insert c images
  have hc : c ∈ U := Finset.mem_insert_self _ _
  have hmem (j : Fin (q + 1)) (x : Fin m) : f j x ∈ U := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  have himages : images.card ≤ (q + 1) * m := by
    have hsum : (∑ j : Fin (q + 1), (Finset.univ.image (f j)).card) ≤
        ∑ _j : Fin (q + 1), m := by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.card_image_le.trans_eq (by simp)
    have h := (Finset.card_biUnion_le (s := Finset.univ)
      (t := fun j : Fin (q + 1) => Finset.univ.image (f j))).trans hsum
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      using h
  have hU : U.card ≤ 1 + (q + 1) * m := by
    change (insert c images).card ≤ _
    have h := Finset.card_insert_le c images
    omega
  let into (j : Fin (q + 1)) : Hom (B j) (Q.induce U) :=
    (f j).toInduce U (hmem j)
  refine ⟨U, hU, hc, ?_⟩
  apply rootForced_of_cross_admissions A (Q.induce U) ⟨c, hc⟩ B hB into
  intro j l hjl x y hx hy
  have hx' : f j x ≠ c := by
    intro h
    exact hx (Subtype.ext h)
  have hy' : f l y ≠ c := by
    intro h
    exact hy (Subtype.ext h)
  let t : Fin 3 → U := ![⟨c, hc⟩, into j x, into l y]
  have ht : t ∈ (Q.induce U).tuples := by
    apply mem_induce.mpr
    have he : Subtype.val ∘ t = ![c, f j x, f l y] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact hcross j l hjl x y hx' hy'
  exact ⟨t, ht, 1, 2, by decide, rfl, rfl⟩

end SingletonTransfer.Palette
