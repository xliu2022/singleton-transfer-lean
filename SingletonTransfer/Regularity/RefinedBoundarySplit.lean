module

public import SingletonTransfer.Regularity.RefinedBoundaryRegularity
public import SingletonTransfer.Regularity.FiberLabeling
public import SingletonTransfer.Regularity.EquitableFaceSplit
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Equitable regular colour refinements on actual boundaries

Each old colour is split separately above each actual boundary, and all
splits are glued into one finite label. The new label remembers the old
colour exactly. Sizes are exact quotient-and-remainder shares of that old
colour; their deviation from a common ambient share is also bounded.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

/-- Equitable splitting adds at most one point to the old density deviation
divided by the number of new colours. -/
theorem equitable_split_card_deviation {X : Type u} [DecidableEq X]
    {E Ω S : Finset X} {q : ℕ} (hq : 0 < q) (j : Fin q)
    {d δ : ℝ} (hsize : S.card = equitableTarget E.card q j)
    (hcount : |(E.card : ℝ) - d * Ω.card| ≤ δ * Ω.card) :
    |(S.card : ℝ) - (d / q) * Ω.card| ≤ (δ / q) * Ω.card + 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hround : |(S.card : ℝ) - (E.card : ℝ) / q| ≤ 1 := by
    rw [hsize]
    exact equitableTarget_abs_sub_le_one E.card hq j
  have hscale : |(E.card : ℝ) / q - (d / q) * Ω.card| ≤ (δ / q) * Ω.card := by
    calc
      _ = |(E.card : ℝ) - d * Ω.card| / q := by
        rw [show (E.card : ℝ) / q - (d / q) * Ω.card =
          ((E.card : ℝ) - d * Ω.card) / q by ring, abs_div, abs_of_pos hqR]
      _ ≤ (δ * Ω.card) / q := div_le_div_of_nonneg_right hcount hqR.le
      _ = _ := by ring
  have ht := (abs_sub_le (S.card : ℝ) ((E.card : ℝ) / q)
    ((d / q) * Ω.card)).trans (add_le_add hround hscale)
  simpa only [add_comm] using ht

namespace RandomSplit

open FacePartition

/-- A uniform cutoff gives one actual finite colour refinement on all
boundaries. The old colour is recovered by the first product projection.
Every refined cell has its exact share of its old colour, reciprocal target
density `1/(a*q)`, and the displayed ambient cardinality error. -/
theorem exists_equitable_regular_colour_refinement_bound
    (k a q s : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (hk : 1 ≤ k) (ha : 0 < a) (hq : 0 < q)
    {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) ≤ n) →
        ∀ (e : Face k I) (B : Type w) (b : LocalVertices V e.val → B)
          (f : LocalVertices V e.val → Fin a),
          (∀ p, (labelCell b p).Nonempty →
            ρ * (n : ℝ) ^ k ≤ (labelCell b p).card) →
          ∀ (δ γ : ℝ), 0 ≤ δ → 0 < γ →
            ((q : ℝ) + 2) * θ + δ / q ≤ γ ^ 2 →
            (∀ p, (labelCell b p).Nonempty → ∀ c,
              RegularOn (labelCell f c) (labelCell b p) (FaceTest s e) (a : ℝ)⁻¹ δ) →
            ∃ g : LocalVertices V e.val → Fin (a * q),
              (∀ x, (finProdFinEquiv.symm (g x)).1 = f x) ∧
              (∀ p c j,
                ((labelCell b p).filter (fun x => g x = finProdFinEquiv (c, j))).card =
                  equitableTarget (labelCell (fun x => (b x, f x)) (p, c)).card q j) ∧
              (∀ p, (labelCell b p).Nonempty → ∀ c j,
                RegularOn ((labelCell b p).filter (fun x => g x = finProdFinEquiv (c, j)))
                  (labelCell b p) (FaceTest s e) ((a * q : ℕ) : ℝ)⁻¹ γ) ∧
              (∀ p, (labelCell b p).Nonempty → FaceTest s e (labelCell b p) → ∀ c j,
                |(((labelCell b p).filter
                    (fun x => g x = finProdFinEquiv (c, j))).card : ℝ) -
                    (labelCell b p).card / ((a * q : ℕ) : ℝ)| ≤
                  (δ / q) * (labelCell b p).card + 1) := by
  let : DecidableEq I := Classical.decEq I
  obtain ⟨N, hN⟩ := exists_equitable_regular_face_split_bound.{u, v}
    k q s I hk hq hθ hρ
  refine ⟨N, ?_⟩
  intro n hn V instV hsize e B b f hlarge δ γ hδ hγ hbudget hreg
  let bf : LocalVertices V e.val → B × Fin a := fun x => (b x, f x)
  have hsub (p : B × Fin a) : labelCell bf p ⊆ labelCell b p.1 := by
    intro x hx
    exact (mem_labelCell b p.1 x).mpr (congrArg Prod.fst ((mem_labelCell bf p x).mp hx))
  have hreg' (p : B × Fin a) (hp : (labelCell b p.1).Nonempty) :
      RegularOn (labelCell bf p) (labelCell b p.1) (FaceTest s e) (a : ℝ)⁻¹ δ := by
    rw [show labelCell bf p = labelCell f p.2 ∩ labelCell b p.1 from
      labelCell_pair_eq_inter_cells b f p.1 p.2]
    exact regularOn_inter_ambient_iff.mpr (hreg p.1 hp p.2)
  have hd := ComplexPartition.reciprocal_mem_unit_interval ha
  have hdq : (a : ℝ)⁻¹ / q = ((a * q : ℕ) : ℝ)⁻¹ := by
    simp only [Nat.cast_mul, mul_inv_rev, div_eq_mul_inv, mul_comm]
  have hlocal (p : B × Fin a) : ∃ χ : labelCell bf p → Fin q,
      (∀ j, (cell (labelCell bf p) χ j).card = equitableTarget (labelCell bf p).card q j) ∧
      ((labelCell b p.1).Nonempty → ∀ j,
        RegularOn (cell (labelCell bf p) χ j) (labelCell b p.1)
          (FaceTest s e) ((a * q : ℕ) : ℝ)⁻¹ γ) := by
    by_cases hp : (labelCell b p.1).Nonempty
    · obtain ⟨χ, hχsize, _hcount, hχreg⟩ := hN n hn V hsize e
        (labelCell bf p) (labelCell b p.1) (hsub p) (hlarge p.1 hp)
        (a : ℝ)⁻¹ δ γ (hreg' p hp) hd hδ hγ hbudget
      refine ⟨χ, hχsize, fun _ j => ?_⟩
      simpa only [hdq] using hχreg j
    · have hΩ : labelCell b p.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
      have hE : labelCell bf p = ∅ := Finset.subset_empty.mp (hΩ ▸ hsub p)
      let χ : labelCell bf p → Fin q := fun x => False.elim (by simpa [hE] using x.property)
      have hc (j : Fin q) : cell (labelCell bf p) χ j = ∅ :=
        Finset.subset_empty.mp (hE ▸ cell_subset (labelCell bf p) χ j)
      refine ⟨χ, ?_, fun hp' => (hp hp').elim⟩
      intro j
      simp only [hc, hE, Finset.card_empty, equitableTarget, Nat.zero_div,
        Nat.zero_mod, Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
  choose χ hχsize hχreg using hlocal
  let t := glueFiberLabels bf χ
  let g : LocalVertices V e.val → Fin (a * q) := fun x => finProdFinEquiv (f x, t x)
  have hcell (p : B) (c : Fin a) (j : Fin q) :
      (labelCell b p).filter (fun x => g x = finProdFinEquiv (c, j)) =
        cell (labelCell bf (p, c)) (χ (p, c)) j := by
    rw [← filter_glueFiberLabels]
    ext x
    simp only [Finset.mem_filter, mem_labelCell, g, t, bf,
      finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
    tauto
  have hnewsize (p : B) (c : Fin a) (j : Fin q) :
      ((labelCell b p).filter (fun x => g x = finProdFinEquiv (c, j))).card =
        equitableTarget (labelCell bf (p, c)).card q j := by
    rw [hcell]
    exact hχsize (p, c) j
  refine ⟨g, ?_, hnewsize, ?_, ?_⟩
  · intro x
    exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (f x, t x))
  · intro p hp c j
    rw [hcell]
    exact hχreg (p, c) hp j
  · intro p hp htest c j
    have hcount := (hreg' (p, c) hp).discrepancyOn hd hδ
      (labelCell b p) htest (Finset.Subset.refl _)
    simp only [discrepancy, Finset.inter_eq_left.mpr (hsub (p, c))] at hcount
    have hdev := equitable_split_card_deviation hq j (hnewsize p c j) hcount
    simpa only [hdq, div_eq_mul_inv, mul_comm] using hdev

end RandomSplit
end SingletonTransfer.Regularity
