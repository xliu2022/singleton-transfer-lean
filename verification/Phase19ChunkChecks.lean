module

public import SingletonTransfer.Regularity.EquitableLabels
public import SingletonTransfer.Regularity.LabelChunks

/-!
Kernel examples for exact equitable targets, genuine label changes, empty
spaces, full chunks, and the actual remainder left in each old label.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer.Regularity

namespace Phase19ChunkChecks

attribute [local instance] Classical.propDecidable

local instance (n : ℕ) : DecidableEq (Fin n) :=
  fun x y => Classical.propDecidable (x = y)

-- 1. Quotient and remainder give the concrete target sizes 4, 3, 3.
example : equitableTarget 10 3 0 = 4 ∧ equitableTarget 10 3 1 = 3 ∧
    equitableTarget 10 3 2 = 3 := by
  norm_num [equitableTarget]

-- 2. These sizes are realized by actual nonempty fibres of a ten-point space.
example : ∃ f : Fin 10 → Fin 3,
    (∀ i, (labelCell f i).card = equitableTarget 10 3 i) ∧
    (∀ i, (labelCell f i).Nonempty) := by
  obtain ⟨f, hf⟩ := exists_equitable_label (X := Fin 10) (by decide : 0 < 3)
  refine ⟨f, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using hf
  · intro i
    apply Finset.card_pos.mp
    rw [hf i]
    exact equitableTarget_pos (by decide) (by decide) i

-- 3. More labels than points produces empty fibres without excluding the case.
example : ∃ f : Fin 2 → Fin 5,
    (labelCell f 0).card = 1 ∧ (labelCell f 1).card = 1 ∧
    (labelCell f 4).card = 0 := by
  obtain ⟨f, hf⟩ := exists_equitable_label (X := Fin 2) (by decide : 0 < 5)
  refine ⟨f, ?_, ?_, ?_⟩ <;> simp only [hf] <;> norm_num [equitableTarget]

-- 4. The zero-point, zero-colour prescribed-cardinality problem is valid.
example : ∃ f : Fin 0 → Fin 0, ∀ i, (labelCell f i).card = 0 := by
  exact exists_label_card (fun _ : Fin 0 => 0) (by simp)

-- 5. Empty spaces also admit every positive number of equitable labels.
example : ∃ f : Fin 0 → Fin 4, ∀ i, (labelCell f i).card = 0 := by
  obtain ⟨f, hf⟩ := exists_equitable_label (X := Fin 0) (by decide : 0 < 4)
  refine ⟨f, ?_⟩
  simpa [equitableTarget] using hf

-- 6. Rebalancing six points all labelled zero into three pairs changes exactly four.
example : ∃ g : Fin 6 → Fin 3,
    (∀ i, (labelCell g i).card = 2) ∧
    (Finset.univ.filter fun x => g x ≠ 0).card = 4 := by
  obtain ⟨g, hg, _⟩ := exists_label_rebalance
    (fun _ : Fin 6 => (0 : Fin 3)) (fun _ => 2) (by simp)
  refine ⟨g, hg, ?_⟩
  have hset : (Finset.univ.filter fun x => g x ≠ 0) = Finset.univ \ labelCell g 0 := by
    ext x
    simp
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), hg 0]
  norm_num

-- 7. If the requested counts already hold, no point needs to change label.
example (f : Fin 7 → Fin 3) : ∃ g : Fin 7 → Fin 3,
    (∀ i, (labelCell g i).card = (labelCell f i).card) ∧ g = f := by
  obtain ⟨g, hg, hchange⟩ := exists_label_rebalance f
    (fun i => (labelCell f i).card) (sum_labelCell_card f)
  refine ⟨g, hg, ?_⟩
  have hz : (Finset.univ.filter fun x => g x ≠ f x).card = 0 := by
    simpa using hchange
  have hempty := Finset.card_eq_zero.mp hz
  funext x
  by_contra hne
  have hx : x ∈ Finset.univ.filter (fun x => g x ≠ f x) := by simp [hne]
  rw [hempty] at hx
  exact Finset.notMem_empty x hx

-- 8. Ten actual points split into three chunks of size three and one leftover point.
example : ∃ P : EqualSizeChunks (Finset.univ : Finset (Fin 10)) 3,
    (∀ i, (P.chunk i).card = 3) ∧ P.remainder.card = 1 := by
  obtain ⟨P⟩ := nonempty_equalSizeChunks (Finset.univ : Finset (Fin 10)) 3
  refine ⟨P, P.chunk_card, ?_⟩
  simpa using P.remainder_card

-- 9. A cell smaller than one chunk is retained entirely in the remainder.
example : ∃ P : EqualSizeChunks (Finset.univ : Finset (Fin 2)) 5,
    P.remainder = Finset.univ := by
  obtain ⟨P⟩ := nonempty_equalSizeChunks (Finset.univ : Finset (Fin 2)) 5
  refine ⟨P, Finset.eq_of_subset_of_card_le P.remainder_subset ?_⟩
  rw [P.remainder_card]
  norm_num

-- 10. Empty old cells have empty remainders and no full chunk labels.
example : ∃ P : EqualSizeChunks (∅ : Finset (Fin 2)) 3,
    P.remainder = ∅ ∧ Fintype.card (Fin ((∅ : Finset (Fin 2)).card / 3)) = 0 := by
  obtain ⟨P⟩ := nonempty_equalSizeChunks (∅ : Finset (Fin 2)) 3
  exact ⟨P, Finset.subset_empty.mp P.remainder_subset, by simp⟩

-- 11. Chunks of size one refine any old labelling and leave no exceptional points.
example (f : Fin 7 → Fin 3) :
    ∃ A : (Σ c, Fin ((labelCell f c).card / 1)) → Finset (Fin 7),
      (∀ i, (A i).card = 1 ∧ A i ⊆ labelCell f i.1) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      Finset.univ.biUnion A = Finset.univ := by
  obtain ⟨A, R, hA, hdisj, _, hcover, hR, _⟩ := exists_label_chunks f (by decide : 0 < 1)
  have hRzero : R.card = 0 := by simpa using hR
  have hRempty := Finset.card_eq_zero.mp hRzero
  refine ⟨A, hA, hdisj, ?_⟩
  simpa [hRempty] using hcover

end Phase19ChunkChecks
