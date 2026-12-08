module

public import SingletonTransfer.Structure.JoinRootRounding
public import SingletonTransfer.Structure.EditHomDensity
public import SingletonTransfer.Hypergraph.CloneDensity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Lattice

/-!
# Edit comparison for arbitrary convergent root orders

The finite comparison is applied with the actual smallest root class.
Its coefficient converges to the coefficient of Lemma 4.3, and the cost
of matching discrepant root orders tends to zero.  No integer rounding
rule for the root orders is imposed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Filter
open scoped Topology BigOperators

attribute [local instance] Classical.propDecidable

universe u v w z

theorem labeledEditDistance_le_one {k : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] (G H : KGraph k V) (hV : 0 < Fintype.card V) :
    labeledEditDistance G H ≤ 1 := by
  rw [← uniformValue_editDifferenceGraph]
  exact uniformValue_le_one _ hV

theorem editDistance_le_one {k : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] (G H : KGraph k V) (hV : 0 < Fintype.card V) :
    editDistance G H ≤ 1 := (editDistance_le_labeled G H).trans
      (labeledEditDistance_le_one G H hV)

def leastRootOrder {I : Type u} [Fintype I] [Nonempty I] (r : I → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty r

theorem leastRootOrder_le {I : Type u} [Fintype I] [Nonempty I]
    (r : I → ℕ) (i : I) : leastRootOrder r ≤ r i :=
  Finset.inf'_le r (Finset.mem_univ i)

theorem leastRootOrder_div {I : Type u} [Fintype I] [Nonempty I]
    (r : I → ℕ) (N : ℕ) :
    (leastRootOrder r : ℝ) / N =
      Finset.univ.inf' Finset.univ_nonempty (fun i => (r i : ℝ) / N) := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro i _
    exact div_le_div_of_nonneg_right (by exact_mod_cast leastRootOrder_le r i)
      (Nat.cast_nonneg N)
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
    change Finset.univ.inf' _ (fun i => (r i : ℝ) / N) ≤ _
    change leastRootOrder r = r i at hi
    rw [hi]
    exact Finset.inf'_le _ (Finset.mem_univ i)

theorem tendsto_leastRootOrder_div {I : Type u} [Fintype I] [Nonempty I]
    {r : ℕ → I → ℕ} {N : ℕ → ℕ} {w : ℝ}
    (hr : ∀ i, Tendsto (fun j => (r j i : ℝ) / N j) atTop (nhds w)) :
    Tendsto (fun j => (leastRootOrder (r j) : ℝ) / N j) atTop (nhds w) := by
  simpa only [leastRootOrder_div, Finset.inf'_const] using
    (Tendsto.finset_inf'_nhds_apply Finset.univ_nonempty (fun i _ => hr i))

theorem tendsto_nat_of_pos_ratio {a N : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (hN : Tendsto N atTop atTop)
    (ha : Tendsto (fun j => (a j : ℝ) / N j) atTop (nhds w)) :
    Tendsto a atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (ha.pos_mul_atTop hw (tendsto_natCast_atTop_atTop.comp hN)).congr'
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))

theorem tendsto_natSubOne_div {a N : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (hN : Tendsto N atTop atTop)
    (ha : Tendsto (fun j => (a j : ℝ) / N j) atTop (nhds w)) :
    Tendsto (fun j => ((a j - 1 : ℕ) : ℝ) / N j) atTop (nhds w) := by
  have hz : Tendsto (fun j => (1 : ℝ) / N j) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hN
  have h := ha.sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [(tendsto_nat_of_pos_ratio hw hN ha).eventually (eventually_ge_atTop 1)]
    with j hj
  rw [Nat.cast_sub hj, Nat.cast_one, sub_div]

theorem natSub_div_eq_max (a b N : ℕ) :
    ((a - b : ℕ) : ℝ) / N = max ((a : ℝ) / N - (b : ℝ) / N) 0 := by
  by_cases hab : b ≤ a
  · rw [Nat.cast_sub hab, sub_div, max_eq_left]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hab)
      (Nat.cast_nonneg N))
  · have hab' : a ≤ b := by omega
    rw [Nat.sub_eq_zero_of_le hab', Nat.cast_zero, zero_div, max_eq_right]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hab')
      (Nat.cast_nonneg N))

def rootOrderEditError {I : Type u} [Fintype I]
    (k N : ℕ) (r s : I → ℕ) : ℝ :=
  (k : ℝ) * ∑ i, ((r i - s i : ℕ) : ℝ) / N

theorem rootOrderEditError_nonneg {I : Type u} [Fintype I]
    (k N : ℕ) (r s : I → ℕ) : 0 ≤ rootOrderEditError k N r s := by
  unfold rootOrderEditError
  positivity

theorem rootOrderEditError_eq {I : Type u} [Fintype I]
    (k N : ℕ) (r s : I → ℕ) :
    rootOrderEditError k N r s = (k : ℝ) / N * ∑ i, ((r i - s i : ℕ) : ℝ) := by
  rw [rootOrderEditError, ← Finset.sum_div]
  ring

theorem tendsto_rootOrderEditError {I : Type u} [Fintype I]
    (k : ℕ) {N : ℕ → ℕ} {r s : ℕ → I → ℕ} {w : ℝ}
    (hr : ∀ i, Tendsto (fun j => (r j i : ℝ) / N j) atTop (nhds w))
    (hs : ∀ i, Tendsto (fun j => (s j i : ℝ) / N j) atTop (nhds w)) :
    Tendsto (fun j => rootOrderEditError k (N j) (r j) (s j)) atTop (nhds 0) := by
  have hi (i : I) : Tendsto (fun j => ((r j i - s j i : ℕ) : ℝ) / N j)
      atTop (nhds 0) := by
    simpa only [natSub_div_eq_max, sub_self, max_self] using
      ((hr i).sub (hs i)).max (tendsto_const_nhds (x := (0 : ℝ)))
  simpa only [rootOrderEditError, Finset.sum_const_zero, mul_zero] using
    (tendsto_finsetSum _ (fun i _ => hi i)).const_mul (k : ℝ)

def generalJoinEditCoefficient (m q d N M : ℕ) : ℝ :=
  ((d : ℝ) / N)⁻¹ ^ (m + 2) +
    (m + 2 : ℕ) / (((q - 2).descFactorial m : ℝ) * ((M : ℝ) / N) ^ m *
      (((M - 1 : ℕ) : ℝ) / N) * ((d : ℝ) / N))

def limitingJoinEditCoefficient (m q : ℕ) (w b : ℝ) : ℝ :=
  b⁻¹ ^ (m + 2) + (m + 2 : ℕ) / (((q - 2).descFactorial m : ℝ) * w ^ m * w * b)

theorem generalJoinEditCoefficient_nonneg (m q d N M : ℕ) :
    0 ≤ generalJoinEditCoefficient m q d N M := by
  unfold generalJoinEditCoefficient
  positivity

theorem generalJoinEditCoefficient_eq (m q d N M : ℕ) :
    generalJoinEditCoefficient m q d N M =
      ((N : ℝ) / d) ^ (m + 2) + (m + 2 : ℕ) * (N : ℝ) ^ 2 /
        ((((q - 2).descFactorial m : ℝ) * ((M : ℝ) / N) ^ m) * (M - 1 : ℕ) * d) := by
  unfold generalJoinEditCoefficient
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem tendsto_generalJoinEditCoefficient {m q : ℕ} (hq : m + 2 ≤ q)
    {d N M : ℕ → ℕ} {w b : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun j => (d j : ℝ) / N j) atTop (nhds b))
    (hM : Tendsto (fun j => (M j : ℝ) / N j) atTop (nhds w)) :
    Tendsto (fun j => generalJoinEditCoefficient m q (d j) (N j) (M j))
      atTop (nhds (limitingJoinEditCoefficient m q w b)) := by
  have hrow := tendsto_natSubOne_div hw hN hM
  have hκ : 0 < ((q - 2).descFactorial m : ℝ) * w ^ m :=
    mul_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))) (pow_pos hw m)
  exact ((hd.inv₀ hb.ne').pow (m + 2)).add
    (tendsto_const_nhds.div
      (((hM.pow m).const_mul ((q - 2).descFactorial m : ℝ)).mul hrow |>.mul hd)
      (mul_pos (mul_pos hκ hw) hb).ne')

theorem coefficient_mul_le_add_abs (a b x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    a * x ≤ b * x + |a - b| := by
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (a - b)) hx0
  have h₂ := mul_le_mul_of_nonneg_left hx1 (abs_nonneg (a - b))
  nlinarith only [h₁, h₂]

/-- Both inequalities of Lemma 4.3 for equal data orders and arbitrary root
orders.  The two error sequences are actual functions tending to zero.
The ambient identification can be chosen arbitrarily. -/
theorem exists_canonicalJoin_edit_errors
    {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
    {m : ℕ} (hm : 0 < m) (hq : m + 2 ≤ Fintype.card I)
    {w b : ℝ} (hw : 0 < w) (hb : 0 < b)
    (D : ℕ → Type v) (R : ℕ → I → Type w) (S : ℕ → I → Type z)
    [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    [∀ j i, Fintype (R j i)] [∀ j i, DecidableEq (R j i)]
    [∀ j i, Fintype (S j i)] [∀ j i, DecidableEq (S j i)]
    (e : ∀ j, JoinVertex (D j) (S j) ≃ JoinVertex (D j) (R j))
    (hN : Tendsto (fun j => Fintype.card (JoinVertex (D j) (R j))) atTop atTop)
    (hd : Tendsto (fun j => (Fintype.card (D j) : ℝ) /
      Fintype.card (JoinVertex (D j) (R j))) atTop (nhds b))
    (hr : ∀ i, Tendsto (fun j => (Fintype.card (R j i) : ℝ) /
      Fintype.card (JoinVertex (D j) (R j))) atTop (nhds w))
    (hs : ∀ i, Tendsto (fun j => (Fintype.card (S j i) : ℝ) /
      Fintype.card (JoinVertex (D j) (R j))) atTop (nhds w))
    (B C : ∀ j, KGraph (m + 2) (D j)) :
    ∃ ε η : ℕ → ℝ,
      Tendsto ε atTop (nhds 0) ∧ Tendsto η atTop (nhds 0) ∧
      (∀ j, 0 ≤ ε j ∧ 0 ≤ η j) ∧ ∀ᶠ j in atTop,
        editDistance (canonicalJoin (B j) (R j))
            ((canonicalJoin (C j) (S j)).relabel (e j)) ≤
          b ^ (m + 2) * editDistance (B j) (C j) + ε j ∧
        editDistance (B j) (C j) ≤
          limitingJoinEditCoefficient m (Fintype.card I) w b *
            editDistance (canonicalJoin (B j) (R j))
              ((canonicalJoin (C j) (S j)).relabel (e j)) + η j := by
  let N j := Fintype.card (JoinVertex (D j) (R j))
  let d j := Fintype.card (D j)
  let r j i := Fintype.card (R j i)
  let s j i := Fintype.card (S j i)
  let M j := leastRootOrder (r j)
  let E j := rootOrderEditError (m + 2) (N j) (r j) (s j)
  let A j := generalJoinEditCoefficient m (Fintype.card I) (d j) (N j) (M j)
  let L := limitingJoinEditCoefficient m (Fintype.card I) w b
  have hM : Tendsto (fun j => (M j : ℝ) / N j) atTop (nhds w) :=
    tendsto_leastRootOrder_div hr
  have hA : Tendsto A atTop (nhds L) :=
    tendsto_generalJoinEditCoefficient hq hw hb hN hd hM
  have hE : Tendsto E atTop (nhds 0) := tendsto_rootOrderEditError (m + 2) hr hs
  let ε j := |((d j : ℝ) / N j) ^ (m + 2) - b ^ (m + 2)| + E j
  let η j := |A j - L| + A j * E j
  have hε : Tendsto ε atTop (nhds 0) := by
    have h := (((hd.pow (m + 2)).sub
      (tendsto_const_nhds (x := b ^ (m + 2)))).abs).add hE
    simpa only [sub_self, abs_zero, zero_add] using h
  have hη : Tendsto η atTop (nhds 0) := by
    have h := ((hA.sub (tendsto_const_nhds (x := L))).abs).add (hA.mul hE)
    simpa only [sub_self, abs_zero, mul_zero, zero_add] using h
  refine ⟨ε, η, hε, hη, ?_, ?_⟩
  · intro j
    have he := rootOrderEditError_nonneg (m + 2) (N j) (r j) (s j)
    have ha := generalJoinEditCoefficient_nonneg m (Fintype.card I) (d j) (N j) (M j)
    exact ⟨add_nonneg (abs_nonneg _) he,
      add_nonneg (abs_nonneg _) (mul_nonneg ha he)⟩
  · filter_upwards [(tendsto_nat_of_pos_ratio hb hN hd).eventually (eventually_ge_atTop 1),
      (tendsto_nat_of_pos_ratio hw hN hM).eventually (eventually_ge_atTop 2),
      hN.eventually (eventually_ge_atTop 1)] with j hdpos hMpos hNpos
    have hdpos' : 0 < Fintype.card (D j) := by omega
    let : Nonempty (D j) := Fintype.card_pos_iff.mp hdpos'
    have h₁ := editDistance_canonicalJoin_le_with_root_error (B j) (C j)
      (by omega : 0 < m + 2) (e j)
    simp only [Nat.cast_sum] at h₁
    rw [← rootOrderEditError_eq] at h₁
    have h₂ := editDistance_data_le_canonicalJoin_with_root_error (B j) (C j)
      hm hq (M j) (by omega) (leastRootOrder_le (r j)) (e j)
    dsimp only at h₂
    simp only [Nat.cast_sum] at h₂
    rw [← generalJoinEditCoefficient_eq, ← rootOrderEditError_eq] at h₂
    have hdata := coefficient_mul_le_add_abs (((d j : ℝ) / N j) ^ (m + 2))
      (b ^ (m + 2)) (editDistance (B j) (C j))
      (editDistance_nonneg _ _) (editDistance_le_one _ _ hdpos')
    have hjoin := coefficient_mul_le_add_abs (A j) L
      (editDistance (canonicalJoin (B j) (R j))
        ((canonicalJoin (C j) (S j)).relabel (e j)))
      (editDistance_nonneg _ _) (editDistance_le_one _ _ (by omega))
    change _ ≤ _ + E j at h₁
    change editDistance (B j) (C j) ≤ A j * (_ + E j) at h₂
    constructor
    · dsimp only [ε]
      linarith only [h₁, hdata]
    · change editDistance (B j) (C j) ≤ L * _ + η j
      dsimp only [η]
      nlinarith only [h₂, hjoin]

end SingletonTransfer.KGraph
