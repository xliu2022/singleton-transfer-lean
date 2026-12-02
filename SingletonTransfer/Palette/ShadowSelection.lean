module

public import SingletonTransfer.Palette.RootForcing
public import SingletonTransfer.Weighted.SetSections

/-!
# Actual common shadow neighbors and root-anchor transversals

A finite weighted union bound selects a common neighbor. Repeatedly
applying it constructs a genuine transversal whose colors pairwise
cooccur, with no sampling or selection hypothesis left over.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {k q : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

theorem exists_common_shadow_neighbor (Q : Palette k V) {μ : V → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (G S : Finset V) (hG : 0 < mass μ G)
    {e : ℝ}
    (hbad : ∀ x ∈ S, mass μ (G.filter fun y => ¬ Q.Cooccurs x y) ≤ e * mass μ G)
    (hbudget : (S.card : ℝ) * e < 1) :
    ∃ y ∈ G, ∀ x ∈ S, Q.Cooccurs x y := by
  classical
  let B := S.biUnion fun x => G.filter fun y => ¬ Q.Cooccurs x y
  have hB : mass μ B ≤ (S.card : ℝ) * e * mass μ G := by
    calc
      _ ≤ ∑ x ∈ S, mass μ (G.filter fun y => ¬ Q.Cooccurs x y) := mass_biUnion_le hμ _ _
      _ ≤ ∑ _x ∈ S, e * mass μ G := Finset.sum_le_sum fun x hx => hbad x hx
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  by_contra hnone
  have hsub : G ⊆ B := by
    intro y hy
    have hex : ∃ x ∈ S, ¬ Q.Cooccurs x y := by
      by_contra! h
      exact hnone ⟨y, hy, h⟩
    obtain ⟨x, hx, hxy⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
  have hle := (mass_mono hμ hsub).trans hB
  have hlt := mul_lt_mul_of_pos_right hbudget hG
  rw [one_mul] at hlt
  exact (not_lt_of_ge hle) hlt

/-- Root blocks with small cross-nonneighbor mass have actual pairwise
cooccurring representatives. -/
theorem exists_pairwise_shadow_transversal (Q : Palette k V) {μ : V → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (G : Fin q → Finset V) (hG : ∀ i, 0 < mass μ (G i))
    {e : ℝ} (he : 0 ≤ e) (hbudget : (q : ℝ) * e < 1)
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ G i,
      mass μ ((G j).filter fun y => ¬ Q.Cooccurs x y) ≤ e * mass μ (G j)) :
    ∃ a : Fin q → V, (∀ i, a i ∈ G i) ∧
      ∀ i j, i ≠ j → Q.Cooccurs (a i) (a j) := by
  classical
  have hex (i : Fin q) : ∃ x, x ∈ G i := by
    obtain ⟨x, hx, _⟩ := (Finset.sum_pos_iff_of_nonneg (fun x _ => hμ x)).mp (hG i)
    exact ⟨x, hx⟩
  choose b hb using hex
  have hind (J : Finset (Fin q)) : ∃ a : Fin q → V,
      (∀ i ∈ J, a i ∈ G i) ∧
        ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Q.Cooccurs (a i) (a j) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨b, by simp, by simp⟩
    | @insert j J hj ih =>
      obtain ⟨a, ha, hacross⟩ := ih
      let S := J.image a
      have hcard : S.card ≤ q := Finset.card_image_le.trans (by
        simpa using (Finset.card_le_univ J))
      have hbad (x : V) (hx : x ∈ S) :
          mass μ ((G j).filter fun y => ¬ Q.Cooccurs x y) ≤ e * mass μ (G j) := by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact hcross i j (fun h => hj (h ▸ hi)) _ (ha i hi)
      have hsmall : (S.card : ℝ) * e < 1 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) he).trans_lt hbudget
      obtain ⟨y, hy, hneighbor⟩ := exists_common_shadow_neighbor Q hμ (G j) S (hG j) hbad hsmall
      have hne (i : Fin q) (hi : i ∈ J) : i ≠ j := fun h => hj (h ▸ hi)
      have hmemS (i : Fin q) (hi : i ∈ J) : a i ∈ S :=
        Finset.mem_image.mpr ⟨i, hi, rfl⟩
      refine ⟨Function.update a j y, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simpa only [Function.update_self] using hy
        · simpa only [Function.update_of_ne (hne i hi)] using ha i hi
      · intro i hi l hl hil
        by_cases hij : i = j
        · subst i
          have hlJ : l ∈ J := (Finset.mem_insert.mp hl).resolve_left (Ne.symm hil)
          simpa only [Function.update_self, Function.update_of_ne (hne l hlJ)] using
            (hneighbor (a l) (hmemS l hlJ)).symm
        · have hiJ : i ∈ J := (Finset.mem_insert.mp hi).resolve_left hij
          by_cases hlj : l = j
          · subst l
            simpa only [Function.update_self, Function.update_of_ne hij] using
              hneighbor (a i) (hmemS i hiJ)
          · have hlJ : l ∈ J := (Finset.mem_insert.mp hl).resolve_left hlj
            simpa only [Function.update_of_ne hij, Function.update_of_ne hlj] using
              hacross i hiJ l hlJ hil
  obtain ⟨a, ha, hcross⟩ := hind Finset.univ
  exact ⟨a, (fun i => ha i (Finset.mem_univ _)),
    fun i j hij => hcross i (Finset.mem_univ _) j (Finset.mem_univ _) hij⟩

end SingletonTransfer.Palette
