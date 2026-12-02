module

public import SingletonTransfer.Regularity.EquitableLabels
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Sigma.Order

/-!
# Integer colour packing with a small decoding error

Order the old colour slots and the new bins consecutively. Decode a bin by
the old colour of its first point. For each old colour, all wrongly decoded
points lie in a single bin. Thus the total loss is at most the number of old
colours times the largest bin, without first balancing the old colours.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u

attribute [local instance] Classical.propDecidable

/-- Prescribed finite colour sizes can be arranged in increasing colour order. -/
theorem exists_monotone_label_card {c N : ℕ} (r : Fin c → ℕ)
    (hr : ∑ i, r i = N) :
    ∃ f : Fin N → Fin c, Monotone f ∧ ∀ i, (labelCell f i).card = r i := by
  classical
  let A := Lex (Σ i : Fin c, Fin (r i))
  have hcard : Fintype.card A = N := by
    calc
      Fintype.card A = Fintype.card (Σ i : Fin c, Fin (r i)) :=
        Fintype.card_congr (Equiv.refl _)
      _ = N := by simpa only [Fintype.card_sigma, Fintype.card_fin] using hr
  let e : Fin N ≃o A := monoEquivOfFin A hcard
  let f : Fin N → Fin c := fun x => (e x).1
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    have h := Sigma.Lex.le_def.mp (e.monotone hxy)
    rcases h with h | ⟨h, _⟩
    · exact h.le
    · exact le_of_eq h
  · intro i
    have hcell : labelCell f i =
        (Finset.univ : Finset (Fin (r i))).image (fun j => e.symm ⟨i, j⟩) := by
      ext x
      simp only [mem_labelCell, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hx
        rcases he : e x with ⟨a, j⟩
        have ha : a = i := by simpa only [f, he] using hx
        subst a
        exact ⟨j, by simp only [← he, OrderIso.symm_apply_apply]⟩
      · rintro ⟨j, rfl⟩
        exact congrArg (fun a : A => a.1) (e.apply_symm_apply (⟨i, j⟩ : A))
    rw [hcell, Finset.card_image_of_injective]
    · exact Finset.card_univ.trans (Fintype.card_fin _)
    · intro x y hxy
      exact eq_of_heq (Sigma.mk.inj (e.symm.injective hxy)).2

section Ordered

variable {X : Type u} [Fintype X] [LinearOrder X] {c M : ℕ}

/-- A nonempty bin is decoded by its first point; empty bins receive colour zero. -/
def firstColourDecoder (f : X → Fin c) (g : X → Fin M) (hc : 0 < c) : Fin M → Fin c :=
  fun j => if hj : (labelCell g j).Nonempty then f ((labelCell g j).min' hj) else ⟨0, hc⟩

theorem firstColourDecoder_eq (f : X → Fin c) (g : X → Fin M) (hc : 0 < c)
    (j : Fin M) (hj : (labelCell g j).Nonempty) :
    firstColourDecoder f g hc j = f ((labelCell g j).min' hj) := by
  simp [firstColourDecoder, hj]

/-- After an old colour has already occurred in an earlier bin, every later
bin meeting that colour starts with the same old colour. -/
theorem firstColourDecoder_eq_of_lt (f : X → Fin c) (g : X → Fin M) (hc : 0 < c)
    (hf : Monotone f) (hg : Monotone g) {x y : X}
    (hcolour : f x = f y) (hbin : g x < g y) :
    firstColourDecoder f g hc (g y) = f y := by
  have hy : y ∈ labelCell g (g y) := (mem_labelCell _ _ _).mpr rfl
  have hnonempty : (labelCell g (g y)).Nonempty := ⟨y, hy⟩
  let z := (labelCell g (g y)).min' hnonempty
  have hzy : z ≤ y := Finset.min'_le _ _ hy
  have hgz : g z = g y :=
    (mem_labelCell _ _ _).mp (Finset.min'_mem _ hnonempty)
  have hxz : x ≤ z := by
    by_contra hn
    have hzx : z ≤ x := (lt_of_not_ge hn).le
    have h := hg hzx
    rw [hgz] at h
    exact (not_le_of_gt hbin) h
  rw [firstColourDecoder_eq f g hc (g y) hnonempty]
  exact le_antisymm (hf hzy) (by simpa only [hcolour] using hf hxz)

/-- All wrongly decoded points of one old colour belong to one new bin. -/
theorem firstColourDecoder_bad_same_bin (f : X → Fin c) (g : X → Fin M) (hc : 0 < c)
    (hf : Monotone f) (hg : Monotone g) {x y : X}
    (hcolour : f x = f y)
    (hx : firstColourDecoder f g hc (g x) ≠ f x)
    (hy : firstColourDecoder f g hc (g y) ≠ f y) : g x = g y := by
  rcases lt_trichotomy (g x) (g y) with h | h | h
  · exact False.elim (hy (firstColourDecoder_eq_of_lt f g hc hf hg hcolour h))
  · exact h
  · exact False.elim (hx (firstColourDecoder_eq_of_lt f g hc hf hg hcolour.symm h))

theorem firstColourDecoder_bad_card_le (f : X → Fin c) (g : X → Fin M) (hc : 0 < c)
    (hf : Monotone f) (hg : Monotone g) {H : ℕ}
    (hsize : ∀ j, (labelCell g j).card ≤ H) (i : Fin c) :
    ((labelCell f i).filter fun x => firstColourDecoder f g hc (g x) ≠ i).card ≤ H := by
  classical
  let B := (labelCell f i).filter fun x => firstColourDecoder f g hc (g x) ≠ i
  change B.card ≤ H
  by_cases hB : B.Nonempty
  · obtain ⟨x, hx⟩ := hB
    have hxi : f x = i := (mem_labelCell _ _ _).mp (Finset.mem_filter.mp hx).1
    have hsub : B ⊆ labelCell g (g x) := by
      intro y hy
      have hyi : f y = i := (mem_labelCell _ _ _).mp (Finset.mem_filter.mp hy).1
      apply (mem_labelCell _ _ _).mpr
      apply firstColourDecoder_bad_same_bin f g hc hf hg (hyi.trans hxi.symm)
      · simpa only [hyi] using (Finset.mem_filter.mp hy).2
      · simpa only [hxi] using (Finset.mem_filter.mp hx).2
    exact (Finset.card_le_card hsub).trans (hsize (g x))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
    exact Nat.zero_le _

end Ordered

/-- Intersecting with all fibres of a finite labelling counts a set exactly once. -/
theorem sum_card_inter_labelCell {X : Type u} [Fintype X] [DecidableEq X]
    {M : ℕ} (A : Finset X) (g : X → Fin M) :
    ∑ j, (A ∩ labelCell g j).card = A.card := by
  classical
  have hcell (j : Fin M) : A ∩ labelCell g j = A.filter fun x => g x = j := by
    ext x
    simp only [Finset.mem_inter, mem_labelCell, Finset.mem_filter]
  simp_rw [hcell]
  simpa only [Finset.mem_univ, Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter A Finset.univ g

/-- Any prescribed column sizes admit an integer transport with at most one
column's worth of decoding error per old colour. -/
theorem exists_colour_packing {c M : ℕ} (hc : 0 < c)
    (r : Fin c → ℕ) (n : Fin M → ℕ) (hsum : ∑ i, r i = ∑ j, n j)
    {H : ℕ} (hsize : ∀ j, n j ≤ H) :
    ∃ (w : Fin c → Fin M → ℕ) (decode : Fin M → Fin c),
      (∀ i, ∑ j, w i j = r i) ∧ (∀ j, ∑ i, w i j = n j) ∧
      (∑ i, ∑ j, if decode j ≠ i then w i j else 0) ≤ c * H := by
  classical
  let N := ∑ i, r i
  obtain ⟨f, hf, hfcard⟩ := exists_monotone_label_card r (N := N) rfl
  obtain ⟨g, hg, hgcard⟩ := exists_monotone_label_card n (N := N) hsum.symm
  let w (i : Fin c) (j : Fin M) := (labelCell f i ∩ labelCell g j).card
  let decode := firstColourDecoder f g hc
  refine ⟨w, decode, ?_, ?_, ?_⟩
  · intro i
    exact (sum_card_inter_labelCell (labelCell f i) g).trans (hfcard i)
  · intro j
    simpa only [w, Finset.inter_comm] using
      (sum_card_inter_labelCell (labelCell g j) f).trans (hgcard j)
  · have heach (i : Fin c) : (∑ j, if decode j ≠ i then w i j else 0) ≤ H := by
      let B := (labelCell f i).filter fun x => decode (g x) ≠ i
      have hcell (j : Fin M) : (B ∩ labelCell g j).card =
          if decode j ≠ i then w i j else 0 := by
        by_cases hji : decode j ≠ i
        · rw [ite_eq_left hji]
          congr 1
          ext x
          simp only [B, Finset.mem_inter, Finset.mem_filter, mem_labelCell]
          constructor
          · exact fun h => ⟨h.1.1, h.2⟩
          · rintro ⟨hxi, hxj⟩
            exact ⟨⟨hxi, hxj ▸ hji⟩, hxj⟩
        · rw [ite_eq_right hji]
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hxB, hxj⟩ := Finset.mem_inter.mp hx
          have hgj := (mem_labelCell _ _ _).mp hxj
          exact (Finset.mem_filter.mp hxB).2 (by simpa only [hgj] using not_not.mp hji)
      calc
        (∑ j, if decode j ≠ i then w i j else 0) =
            ∑ j, (B ∩ labelCell g j).card :=
          Finset.sum_congr rfl fun j _ => (hcell j).symm
        _ = B.card := sum_card_inter_labelCell B g
        _ ≤ H := firstColourDecoder_bad_card_le f g hc hf hg
          (fun j => (hgcard j).le.trans (hsize j)) i
    calc
      (∑ i, ∑ j, if decode j ≠ i then w i j else 0) ≤ ∑ _i : Fin c, H :=
        Finset.sum_le_sum fun i _ => heach i
      _ = c * H := by simp

/-- Uniform equitable new bins can be packed with an explicit small decoding
loss, even when old colours are empty or have arbitrary relative sizes. -/
theorem exists_equitable_colour_packing {c M : ℕ} (hc : 0 < c) (hM : 0 < M)
    (r : Fin c → ℕ) :
    ∃ (w : Fin c → Fin M → ℕ) (decode : Fin M → Fin c),
      (∀ i, ∑ j, w i j = r i) ∧
      (∀ j, ∑ i, w i j = equitableTarget (∑ i, r i) M j) ∧
      (∑ i, ∑ j, if decode j ≠ i then w i j else 0) ≤ c * ((∑ i, r i) / M + 1) := by
  exact exists_colour_packing hc r (equitableTarget (∑ i, r i) M)
    (sum_equitableTarget _ hM).symm (fun j => (equitableTarget_bounds _ _ j).2)

end SingletonTransfer.Regularity
