module

public import SingletonTransfer.Regularity.AmplifiedCountingStep
public import SingletonTransfer.Regularity.CountingDeletions

/-!
# Amplified counting of a whole top layer

The pair-overlap estimate is needed only for the lower complex. Additional
top constraints shrink its fibers, so the same estimate applies throughout
the actual top-face deletion argument. No representability assumption for
those residual fibers is introduced.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

omit [LinearOrder I] [∀ i, Nonempty (V i)] in
/-- Imposing more global constraints can only decrease the average
pair-intersection of the actual outside fibers. -/
theorem average_pair_fiber_inter_mono
    {A B : Finset (∀ i, V i)} (hAB : A ⊆ B) (X : Finset I) :
    average (fun b : LocalVertices V (Finset.univ \ X) =>
      average (fun c : LocalVertices V (Finset.univ \ X) =>
        ((fiber A X b ∩ fiber A X c).card : ℝ))) ≤
    average (fun b : LocalVertices V (Finset.univ \ X) =>
      average (fun c : LocalVertices V (Finset.univ \ X) =>
        ((fiber B X b ∩ fiber B X c).card : ℝ))) := by
  apply average_mono
  intro b
  apply average_mono
  intro c
  exact_mod_cast Finset.card_le_card
    (Finset.inter_subset_inter (fiber_mono hAB X b) (fiber_mono hAB X c))

/-- The overlap estimate for a fixed subpattern suffices after any
additional constraints have been imposed. -/
theorem globalDomain_insert_discrepancy_le_of_subpattern_overlap
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (L H : Finset (Finset I)) (hLH : L ⊆ H)
    {k q : ℕ} (e : Face k I) (hk : 0 < k)
    (hH : ∀ Y ∈ H, ¬ e.val ⊆ Y)
    (hfaces : ∀ Y, Y ⊆ e.val → 0 < Y.card → Y.card < e.val.card → Y ∈ L)
    {d δ ε μ : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (hq : 0 < q)
    (hreg : DiscrepancyOn (R e.val) (lowerDomain R e.val)
      (FacePartition.FaceTest q e) d δ)
    (hoverlap : average (fun b : LocalVertices V (Finset.univ \ e.val) =>
      average (fun c : LocalVertices V (Finset.univ \ e.val) =>
        ((fiber (globalDomain R L) e.val b ∩
          fiber (globalDomain R L) e.val c).card : ℝ))) ≤
            2 * μ ^ 2 * ((lowerDomain R e.val).card : ℝ))
    (hbudget : δ / (q : ℝ) + ((q : ℝ) - 1) * μ ^ 2 ≤ ε * μ) :
    |((globalDomain R (insert e.val H)).card : ℝ) -
      d * (globalDomain R H).card| ≤
      ε * μ * ((lowerDomain R e.val).card : ℝ) *
        (Fintype.card (LocalVertices V (Finset.univ \ e.val)) : ℝ) := by
  apply globalDomain_insert_discrepancy_le_of_overlap R H e hk hH
    (lowerDomain R e.val)
    (fiber_subset_lowerDomain R H e.val (fun Y hYX hY hcard =>
      hLH (hfaces Y hYX hY hcard))) hd hq hreg
  · exact (average_pair_fiber_inter_mono (globalDomain_mono R hLH) e.val).trans hoverlap
  · exact hbudget

/-- A finite top layer is counted by telescoping actual insertions over
the fixed lower pattern. The same lower-fiber overlap bound is used at
every stage, and each top face may use its own test count and budget. -/
theorem card_globalDomain_union_approx_top_product_of_overlap
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (L T : Finset (Finset I)) {k : ℕ} (hk : 0 < k)
    (hL : ∀ Y ∈ L, Y.card < k) (hT : ∀ X ∈ T, X.card = k)
    (hfaces : ∀ X ∈ T, ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ L)
    (q : Finset I → ℕ) (d δ ε μ : Finset I → ℝ)
    (hd : ∀ X ∈ T, d X ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ X ∈ T, 0 < q X)
    (hreg : ∀ X ∈ T, DiscrepancyOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest (q X) (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X))
    (hoverlap : ∀ X ∈ T,
      average (fun b : LocalVertices V (Finset.univ \ X) =>
        average (fun c : LocalVertices V (Finset.univ \ X) =>
          ((fiber (globalDomain R L) X b ∩
            fiber (globalDomain R L) X c).card : ℝ))) ≤
              2 * (μ X) ^ 2 * ((lowerDomain R X).card : ℝ))
    (hbudget : ∀ X ∈ T,
      δ X / (q X : ℝ) + ((q X : ℝ) - 1) * (μ X) ^ 2 ≤ ε X * μ X) :
    |((globalDomain R (L ∪ T)).card : ℝ) -
      (∏ X ∈ T, d X) * (globalDomain R L).card| ≤
      ∑ X ∈ T, ε X * μ X * ((lowerDomain R X).card : ℝ) *
        (Fintype.card (LocalVertices V (Finset.univ \ X)) : ℝ) := by
  let C (S : Finset (Finset I)) : ℝ := (globalDomain R (L ∪ S)).card
  let E (X : Finset I) : ℝ := ε X * μ X * ((lowerDomain R X).card : ℝ) *
    (Fintype.card (LocalVertices V (Finset.univ \ X)) : ℝ)
  have hstep : ∀ S : Finset (Finset I), S ⊆ T → True → S.Nonempty →
      ∃ X ∈ S, True ∧ |C S - d X * C (S.erase X)| ≤ E X := by
    intro S hST _ hS
    obtain ⟨X, hX⟩ := hS
    have hXT := hST hX
    refine ⟨X, hX, trivial, ?_⟩
    have hno : ∀ Y ∈ L ∪ S.erase X, ¬ X ⊆ Y := by
      intro Y hY hXY
      rcases Finset.mem_union.mp hY with hYL | hYS
      · have hc := Finset.card_le_card hXY
        have := hL Y hYL
        rw [hT X hXT] at hc
        omega
      · have hYS' := Finset.mem_erase.mp hYS
        have heq : X = Y := Finset.eq_of_subset_of_card_le hXY (by
          rw [hT X hXT, hT Y (hST hYS'.2)])
        exact hYS'.1 heq.symm
    have hs := globalDomain_insert_discrepancy_le_of_subpattern_overlap
      R L (L ∪ S.erase X) Finset.subset_union_left
      (⟨X, rfl⟩ : Face X.card I) (by rw [hT X hXT]; exact hk)
      hno (hfaces X hXT) (hd X hXT) (hq X hXT) (hreg X hXT)
      (hoverlap X hXT) (hbudget X hXT)
    have heq : insert X (L ∪ S.erase X) = L ∪ S := by
      ext Y
      by_cases hYX : Y = X
      · subst Y
        simp [hX]
      · simp [hYX]
    simpa only [heq, C, E] using hs
  have ht := Counting.approx_product_of_admissible_deletions C (fun _ => True)
    T d E hd trivial hstep
  simpa only [C, E, Finset.union_empty] using ht

omit [LinearOrder I] [∀ i, Nonempty (V i)] in
/-- Local lower-domain volume bounds put every amplified top-face error
on the same full lower-density scale. -/
theorem top_count_error_le_of_volume
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (T : Finset (Finset I)) (α μ : Finset I → ℝ) {ε p : ℝ}
    (hε : 0 ≤ ε) (hμ : ∀ X ∈ T, 0 ≤ μ X)
    (hfactor : ∀ X ∈ T, α X * μ X = p)
    (hvol : ∀ X ∈ T, ((lowerDomain R X).card : ℝ) ≤
      2 * α X * (Fintype.card (LocalVertices V X) : ℝ)) :
    (∑ X ∈ T, ε * μ X * ((lowerDomain R X).card : ℝ) *
      (Fintype.card (LocalVertices V (Finset.univ \ X)) : ℝ)) ≤
        2 * (T.card : ℝ) * ε * p * (Fintype.card (∀ i, V i) : ℝ) := by
  calc
    _ ≤ ∑ _X ∈ T, 2 * ε * p * (Fintype.card (∀ i, V i) : ℝ) := by
      apply Finset.sum_le_sum
      intro X hX
      calc
        _ ≤ ε * μ X * (2 * α X *
            (Fintype.card (LocalVertices V X) : ℝ)) *
              (Fintype.card (LocalVertices V (Finset.univ \ X)) : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hvol X hX) (mul_nonneg hε (hμ X hX)))
            (Nat.cast_nonneg _)
        _ = _ := by
          rw [card_global_eq_mul (V := V) X, Nat.cast_mul, ← hfactor X hX]
          ring
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

omit [LinearOrder I] [∀ i, Nonempty (V i)] in
/-- A quarter-error lower count and a quarter-product top error leave
at least half of the complete product prediction. -/
theorem card_globalDomain_union_ge_half_product
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (L T : Finset (Finset I)) (d : Finset I → ℝ) {ε p : ℝ}
    (hp : 0 ≤ p) (hd : ∀ X ∈ T, 0 ≤ d X)
    (hbase : (3 / 4 : ℝ) * p * (Fintype.card (∀ i, V i) : ℝ) ≤
      (globalDomain R L).card)
    (hcount : |((globalDomain R (L ∪ T)).card : ℝ) -
      (∏ X ∈ T, d X) * (globalDomain R L).card| ≤
        2 * (T.card : ℝ) * ε * p * (Fintype.card (∀ i, V i) : ℝ))
    (hbudget : 2 * (T.card : ℝ) * ε ≤ (∏ X ∈ T, d X) / 4) :
    (1 / 2 : ℝ) * (∏ X ∈ T, d X) * p *
      (Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R (L ∪ T)).card := by
  have hD : 0 ≤ ∏ X ∈ T, d X := Finset.prod_nonneg hd
  have hN : (0 : ℝ) ≤ Fintype.card (∀ i, V i) := Nat.cast_nonneg _
  have hb := mul_le_mul_of_nonneg_left hbase hD
  have he := mul_le_mul_of_nonneg_right hbudget (mul_nonneg hp hN)
  have hc := (abs_le.mp hcount).1
  nlinarith only [hb, he, hc]

omit [LinearOrder I] in
/-- A positive lower density and positive top densities give an actual
full assignment from the half-product count. -/
theorem globalDomain_union_nonempty_of_half_product
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (L T : Finset (Finset I)) (d : Finset I → ℝ) {p : ℝ}
    (hp : 0 < p) (hd : ∀ X ∈ T, 0 < d X)
    (hcount : (1 / 2 : ℝ) * (∏ X ∈ T, d X) * p *
      (Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R (L ∪ T)).card) :
    (globalDomain R (L ∪ T)).Nonempty := by
  have hD : 0 < ∏ X ∈ T, d X := Finset.prod_pos hd
  have hN : (0 : ℝ) < Fintype.card (∀ i, V i) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (0 : ℝ) < (globalDomain R (L ∪ T)).card :=
    (mul_pos (mul_pos (mul_pos (by norm_num) hD) hp) hN).trans_le hcount
  exact Finset.card_pos.mp (by exact_mod_cast hc)

end SingletonTransfer.Regularity.PartiteComplex
