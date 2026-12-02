module

public import SingletonTransfer.Regularity.RegularityEdits
public import SingletonTransfer.Regularity.UnionDiscrepancy

/-!
# Regularity when both the relation and its boundary change

A test in the new boundary splits into its intersection with the old
boundary and the new points. The old regularity controls the first part;
the actual number of added boundary points controls the second. Relation
edits and a changed target density then have their usual additive costs.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped symmDiff

universe u

variable {X : Type u} [DecidableEq X]

/-- Splitting a test along an actual boundary splits its discrepancy exactly. -/
theorem discrepancy_inter_add_sdiff (E B Ω : Finset X) (d : ℝ) :
    discrepancy E B d = discrepancy E (B ∩ Ω) d + discrepancy E (B \ Ω) d := by
  have hcover : (B ∩ Ω) ∪ (B \ Ω) = B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : (B ∩ Ω) ∩ (B \ Ω) = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty]
    tauto
  have h := discrepancy_union E (B ∩ Ω) (B \ Ω) d
  simpa only [hcover, hdisj, discrepancy, Finset.inter_empty, Finset.card_empty,
    Nat.cast_zero, mul_zero, sub_zero, add_zero] using h

/-- Only newly added boundary points contribute to the change-of-boundary loss. -/
theorem DiscrepancyOn.change_ambient_count
    {E Ω Ω' : Finset X} {test : Finset X → Prop} {d θ : ℝ}
    (h : DiscrepancyOn E Ω test d θ) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hinter : ∀ B, test B → test (B ∩ Ω))
    {B : Finset X} (hB : test B) (hBΩ : B ⊆ Ω') :
    |discrepancy E B d| ≤ θ * Ω.card + (Ω' \ Ω).card := by
  rw [discrepancy_inter_add_sdiff E B Ω d]
  have hsmall : ((B \ Ω).card : ℝ) ≤ (Ω' \ Ω).card := by
    have hsub : B \ Ω ⊆ Ω' \ Ω := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hBΩ (Finset.mem_sdiff.mp hx).1,
        (Finset.mem_sdiff.mp hx).2⟩
    exact_mod_cast Finset.card_le_card hsub
  exact (abs_add_le _ _).trans (add_le_add
    (h (B ∩ Ω) (hinter B hB) Finset.inter_subset_right)
    ((abs_discrepancy_le_card E (B \ Ω) hd).trans hsmall))

/-- Simultaneous changes of the source, boundary and target have separate
actual finite-count costs. No bound on the number of colours is involved. -/
theorem DiscrepancyOn.edit_ambient_count
    {E F Ω Ω' : Finset X} {test : Finset X → Prop} {d d' θ : ℝ}
    (h : DiscrepancyOn E Ω test d θ) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hinter : ∀ B, test B → test (B ∩ Ω))
    {B : Finset X} (hB : test B) (hBΩ : B ⊆ Ω') :
    |discrepancy F B d'| ≤ θ * Ω.card + (Ω' \ Ω).card +
      ((E ∆ F) ∩ Ω').card + |d - d'| * B.card := by
  have hsource : (((E ∆ F) ∩ B).card : ℝ) ≤ ((E ∆ F) ∩ Ω').card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left hBΩ)
  have hchange := (abs_discrepancy_sub_le E F B d d').trans
    (add_le_add hsource le_rfl)
  have htri : |discrepancy F B d'| ≤ |discrepancy E B d| +
      |discrepancy E B d - discrepancy F B d'| := by
    simpa only [sub_sub_cancel] using
      abs_sub (discrepancy E B d) (discrepancy E B d - discrepancy F B d')
  have hold := h.change_ambient_count hd hinter hB hBΩ
  exact (htri.trans (add_le_add hold hchange)).trans_eq (by ring)

/-- Global edit budgets preserve regularity on any sufficiently large new
boundary. The new boundary need not be contained in the old one. -/
theorem RegularOn.edit_ambient_of_global_budget [Fintype X]
    {E F Ω Ω' : Finset X} {test : Finset X → Prop}
    {d d' δ ε β η σ ρ : ℝ}
    (h : RegularOn E Ω test d δ) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hΩ' : Ω'.Nonempty)
    (hinter : ∀ B, test B → test (B ∩ Ω))
    (hvolume : ρ * (Fintype.card X : ℝ) ≤ Ω'.card)
    (hboundary : ((Ω' \ Ω).card : ℝ) ≤ β * Fintype.card X)
    (hsource : (((E ∆ F) ∩ Ω').card : ℝ) ≤ η * Fintype.card X)
    (hshift : |d - d'| ≤ σ)
    (hbudget : δ + β + η + σ ≤ ρ * ε ^ 2) :
    RegularOn F Ω' test d' ε := by
  apply DiscrepancyOn.regularOn (δ := ε) ?_ hΩ' hε
  intro B hB hBΩ
  have hold := (h.discrepancyOn hd hδ).edit_ambient_count (F := F) (d' := d')
    hd hinter hB hBΩ
  have hΩcard : (Ω.card : ℝ) ≤ Fintype.card X := by
    exact_mod_cast Finset.card_le_univ Ω
  have hBcard : (B.card : ℝ) ≤ Fintype.card X := by
    exact_mod_cast Finset.card_le_univ B
  have htarget : |d - d'| * (B.card : ℝ) ≤ σ * Fintype.card X :=
    (mul_le_mul_of_nonneg_left hBcard (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hshift (Nat.cast_nonneg _))
  have htotal := hold.trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hΩcard hδ) hboundary) hsource) htarget)
  have hscale := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg (Fintype.card X))
  have hvol := mul_le_mul_of_nonneg_left hvolume (sq_nonneg ε)
  nlinarith

end SingletonTransfer.Regularity
