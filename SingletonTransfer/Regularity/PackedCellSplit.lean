module

public import SingletonTransfer.Regularity.ColourPacking
public import SingletonTransfer.Regularity.FiberLabeling
public import SingletonTransfer.Regularity.PrescribedCellSplit

/-!
# Packing actual colour cells with simultaneous test control

The integer transport is realised by splitting each old colour separately.
The resulting global labels have the prescribed sizes, a small decoding
error, and simultaneous count estimates on every supplied test.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {X : Type u} [Fintype X] [DecidableEq X] {c M : ℕ}

/-- An actual old/new intersection is exactly the local split cell. -/
theorem inter_labelCell_glueFiberLabels (f : X → Fin c)
    (χ : ∀ i, labelCell f i → Fin M) (i : Fin c) (j : Fin M) :
    labelCell f i ∩ labelCell (glueFiberLabels f χ) j =
      RandomSplit.cell (labelCell f i) (χ i) j := by
  rw [← filter_glueFiberLabels]
  ext x
  simp only [Finset.mem_inter, mem_labelCell, Finset.mem_filter]

/-- Count a glued cell on a test by summing its disjoint old-colour pieces. -/
theorem card_labelCell_glueFiberLabels_inter (f : X → Fin c)
    (χ : ∀ i, labelCell f i → Fin M) (j : Fin M) (S : Finset X) :
    (labelCell (glueFiberLabels f χ) j ∩ S).card =
      ∑ i, (RandomSplit.cell (labelCell f i) (χ i) j ∩ S).card := by
  have heq (i : Fin c) :
      (labelCell (glueFiberLabels f χ) j ∩ S) ∩ labelCell f i =
        RandomSplit.cell (labelCell f i) (χ i) j ∩ S := by
    rw [← inter_labelCell_glueFiberLabels]
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [← sum_card_inter_labelCell (labelCell (glueFiberLabels f χ) j ∩ S) f]
  exact Finset.sum_congr rfl fun i _ => congrArg Finset.card (heq i)

/-- The cardinality of a glued cell is the sum of its exact local targets. -/
theorem card_labelCell_glueFiberLabels (f : X → Fin c)
    (χ : ∀ i, labelCell f i → Fin M) (j : Fin M) :
    (labelCell (glueFiberLabels f χ) j).card =
      ∑ i, (RandomSplit.cell (labelCell f i) (χ i) j).card := by
  simpa only [Finset.inter_univ] using
    card_labelCell_glueFiberLabels_inter f χ j Finset.univ

/-- The decoding loss is exactly the off-decoder mass of the actual
old/new intersection matrix. -/
theorem card_changedLabels_decode_eq (f : X → Fin c) (g : X → Fin M)
    (decode : Fin M → Fin c) :
    (changedLabels f (decode ∘ g)).card =
      ∑ i, ∑ j, if decode j ≠ i then (labelCell f i ∩ labelCell g j).card else 0 := by
  classical
  let A := changedLabels f (decode ∘ g)
  have heq (i : Fin c) (j : Fin M) :
      ((A ∩ labelCell f i) ∩ labelCell g j).card =
        if decode j ≠ i then (labelCell f i ∩ labelCell g j).card else 0 := by
    by_cases hji : decode j ≠ i
    · rw [ite_eq_left hji]
      congr 1
      ext x
      simp only [A, Finset.mem_inter, mem_changedLabels, mem_labelCell,
        Function.comp_apply]
      constructor
      · exact fun h => ⟨h.1.2, h.2⟩
      · rintro ⟨hxi, hxj⟩
        refine ⟨⟨?_, hxi⟩, hxj⟩
        simpa only [hxi, hxj, ne_comm] using hji
    · rw [ite_eq_right hji]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨⟨hxA, hxi⟩, hxj⟩ := Finset.mem_inter.mp hx |>.imp_left Finset.mem_inter.mp
      have hfi := (mem_labelCell _ _ _).mp hxi
      have hgj := (mem_labelCell _ _ _).mp hxj
      have hbad := (mem_changedLabels f (decode ∘ g) x).mp hxA
      apply hbad
      simpa only [Function.comp_apply, hfi, hgj] using (not_not.mp hji).symm
  change A.card = _
  rw [← sum_card_inter_labelCell A f]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sum_card_inter_labelCell (A ∩ labelCell f i) g]
  exact Finset.sum_congr rfl fun j _ => heq i j

/-- Prescribed output bins can be realised inside arbitrary actual old
colours, retaining all test counts and changing at most `c * H` decoded
labels. Empty old fibres are handled without a concentration assumption. -/
theorem exists_packed_split_test_counts {A : Type v} [Fintype A]
    (hc : 0 < c) (f : X → Fin c) (n : Fin M → ℕ)
    (hn : ∑ j, n j = Fintype.card X) {H : ℕ} (hsize : ∀ j, n j ≤ H)
    (S : A → Finset X) {η : ℝ} (hη : 0 ≤ η)
    (hfailure : ∀ i, (labelCell f i).Nonempty →
      2 * (M : ℝ) * (Fintype.card A + 1) *
        Real.exp (-2 * η ^ 2 / (labelCell f i).card) < 1) :
    ∃ (w : Fin c → Fin M → ℕ) (decode : Fin M → Fin c) (g : X → Fin M),
      (∀ i, ∑ j, w i j = (labelCell f i).card) ∧
      (∀ j, ∑ i, w i j = n j) ∧
      (∀ i j, (labelCell f i ∩ labelCell g j).card = w i j) ∧
      (∀ j, (labelCell g j).card = n j) ∧
      (changedLabels f (decode ∘ g)).card ≤ c * H ∧
      (∀ j a, |((labelCell g j ∩ S a).card : ℝ) -
        ∑ i, ((w i j : ℝ) / (labelCell f i).card) *
          (labelCell f i ∩ S a).card| ≤ (c : ℝ) * ((M : ℝ) + 1) * η) := by
  classical
  obtain ⟨w, decode, hrow, hcol, hbad⟩ := exists_colour_packing hc
    (fun i => (labelCell f i).card) n ((sum_labelCell_card f).trans hn.symm) hsize
  have hex (i : Fin c) := RandomSplit.exists_prescribed_split_test_counts
    (labelCell f i) (w i) (hrow i) S hη (hfailure i)
  choose χ hχsize hχtest using hex
  let g := glueFiberLabels f χ
  have hmatrix (i : Fin c) (j : Fin M) :
      (labelCell f i ∩ labelCell g j).card = w i j := by
    rw [inter_labelCell_glueFiberLabels]
    exact hχsize i j
  refine ⟨w, decode, g, hrow, hcol, hmatrix, ?_, ?_, ?_⟩
  · intro j
    rw [card_labelCell_glueFiberLabels]
    simpa only [hχsize] using hcol j
  · rw [card_changedLabels_decode_eq]
    simpa only [hmatrix] using hbad
  · intro j a
    rw [card_labelCell_glueFiberLabels_inter, Nat.cast_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |((RandomSplit.cell (labelCell f i) (χ i) j ∩ S a).card : ℝ) -
          ((w i j : ℝ) / (labelCell f i).card) *
            (labelCell f i ∩ S a).card| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin c, ((M : ℝ) + 1) * η :=
        Finset.sum_le_sum fun i _ => hχtest i j a
      _ = (c : ℝ) * ((M : ℝ) + 1) * η := by simp [mul_assoc]

end SingletonTransfer.Regularity
