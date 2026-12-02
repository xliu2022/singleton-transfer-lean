module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Balancing root weights

The elementary symmetric sum of nonnegative weights with prescribed total
is largest at equal weights.  The proof uses pair averaging and compactness:
among maximizers choose one with least squared norm, which must be constant.
-/

@[expose] public section

noncomputable section

open Finset

namespace SingletonTransfer
namespace RootBalance

variable {ι : Type*} [DecidableEq ι]

/-- The elementary symmetric sum over a finite set of coordinates. -/
def elementary (s : Finset ι) (j : ℕ) (w : ι → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard j, ∏ i ∈ t, w i

omit [DecidableEq ι] in
@[simp] theorem elementary_zero (s : Finset ι) (w : ι → ℝ) :
    elementary s 0 w = 1 := by simp [elementary]

omit [DecidableEq ι] in
theorem elementary_nonneg (s : Finset ι) (j : ℕ) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) : 0 ≤ elementary s j w := by
  apply Finset.sum_nonneg
  intro t ht
  exact Finset.prod_nonneg fun i hi => hw i ((Finset.mem_powersetCard.mp ht).1 hi)

omit [DecidableEq ι] in
theorem elementary_congr (s : Finset ι) (j : ℕ) {w u : ι → ℝ}
    (h : ∀ i ∈ s, w i = u i) : elementary s j w = elementary s j u := by
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.prod_congr rfl
  intro i hi
  exact h i ((Finset.mem_powersetCard.mp ht).1 hi)

theorem elementary_insert_succ (s : Finset ι) (j : ℕ) (w : ι → ℝ)
    {a : ι} (ha : a ∉ s) :
    elementary (insert a s) (j + 1) w =
      elementary s (j + 1) w + w a * elementary s j w := by
  simp only [elementary, ← Finset.esymm_map_val]
  rw [Finset.insert_val_of_notMem ha, Multiset.map_cons]
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map,
    Multiset.sum_map_mul_left]

omit [DecidableEq ι] in
theorem elementary_const (s : Finset ι) (j : ℕ) (c : ℝ) :
    elementary s j (fun _ => c) = (s.card.choose j : ℝ) * c ^ j := by
  unfold elementary
  calc
    _ = ∑ t ∈ s.powersetCard j, c ^ j := by
      apply Finset.sum_congr rfl
      intro t ht
      simp [(Finset.mem_powersetCard.mp ht).2]
    _ = _ := by simp

omit [DecidableEq ι] in
theorem continuous_elementary (s : Finset ι) (j : ℕ) :
    Continuous (elementary s j : (ι → ℝ) → ℝ) := by
  unfold elementary
  exact continuous_finsetSum _ fun t _ =>
    continuous_finsetProd _ fun i _ => continuous_apply i

/-- Average exactly two coordinates. -/
def averagePair (w : ι → ℝ) (a b : ι) : ι → ℝ :=
  Function.update (Function.update w a ((w a + w b) / 2)) b ((w a + w b) / 2)

@[simp] theorem averagePair_left (w : ι → ℝ) {a b : ι} (hab : a ≠ b) :
    averagePair w a b a = (w a + w b) / 2 := by
  simp [averagePair, hab]

@[simp] theorem averagePair_right (w : ι → ℝ) (a b : ι) :
    averagePair w a b b = (w a + w b) / 2 := by simp [averagePair]

theorem averagePair_other (w : ι → ℝ) {a b i : ι} (hia : i ≠ a) (hib : i ≠ b) :
    averagePair w a b i = w i := by simp [averagePair, hia, hib]

theorem averagePair_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (a b : ι) :
    ∀ i, 0 ≤ averagePair w a b i := by
  intro i
  by_cases hib : i = b
  · subst i
    simp only [averagePair_right]
    exact div_nonneg (add_nonneg (hw a) (hw b)) (by norm_num)
  by_cases hia : i = a
  · subst i
    simp only [averagePair, Function.update_of_ne hib, Function.update_self]
    exact div_nonneg (add_nonneg (hw a) (hw b)) (by norm_num)
  · rw [averagePair_other w hia hib]
    exact hw i

private theorem elementary_pair (s : Finset ι) (j : ℕ) (w : ι → ℝ)
    {a b : ι} (hab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s) :
    elementary (insert a (insert b s)) (j + 2) w =
      elementary s (j + 2) w + (w a + w b) * elementary s (j + 1) w +
        (w a * w b) * elementary s j w := by
  rw [show j + 2 = (j + 1) + 1 by omega,
    elementary_insert_succ _ _ _ (by simp [ha, hab]),
    elementary_insert_succ _ _ _ hb,
    elementary_insert_succ _ _ _ hb]
  ring

private theorem elementary_pair_one (s : Finset ι) (w : ι → ℝ)
    {a b : ι} (hab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s) :
    elementary (insert a (insert b s)) 1 w = elementary s 1 w + w a + w b := by
  rw [show 1 = 0 + 1 by rfl,
    elementary_insert_succ _ _ _ (by simp [ha, hab]),
    elementary_insert_succ _ _ _ hb]
  simp only [elementary_zero]
  ring

theorem elementary_le_averagePair [Fintype ι] (j : ℕ) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {a b : ι} (hab : a ≠ b) :
    elementary univ j w ≤ elementary univ j (averagePair w a b) := by
  let s := (univ.erase a).erase b
  have ha : a ∉ s := by simp [s]
  have hb : b ∉ s := by simp [s]
  have hu : (univ : Finset ι) = insert a (insert b s) := by
    ext i
    by_cases hia : i = a <;> by_cases hib : i = b <;> simp_all [s]
  have he (l : ℕ) : elementary s l (averagePair w a b) = elementary s l w := by
    apply elementary_congr
    intro i hi
    have hi' := Finset.mem_erase.mp hi
    have hi'' := Finset.mem_erase.mp hi'.2
    exact averagePair_other w hi''.1 hi'.1
  rw [hu]
  rcases j with (_ | _ | j)
  · simp
  · rw [elementary_pair_one s w hab ha hb,
      elementary_pair_one s (averagePair w a b) hab ha hb, he]
    simp only [averagePair_left w hab, averagePair_right]
    linarith
  · rw [elementary_pair s j w hab ha hb,
      elementary_pair s j (averagePair w a b) hab ha hb, he, he, he]
    simp only [averagePair_left w hab, averagePair_right]
    have hn := elementary_nonneg s j (fun i _ => hw i)
    have hs := sq_nonneg (w a - w b)
    nlinarith


private theorem sum_pair [Fintype ι] (f : ι → ℝ) {a b : ι} (hab : a ≠ b) :
    (∑ i, f i) = f a + f b + ∑ i ∈ (univ.erase a).erase b, f i := by
  rw [← Finset.sum_erase_add univ f (Finset.mem_univ a),
    ← Finset.sum_erase_add (univ.erase a) f (a := b) (by simp [hab.symm])]
  ring

theorem sum_averagePair [Fintype ι] (w : ι → ℝ) {a b : ι} (hab : a ≠ b) :
    (∑ i, averagePair w a b i) = ∑ i, w i := by
  rw [sum_pair (averagePair w a b) hab, sum_pair w hab,
    averagePair_left w hab, averagePair_right]
  have hs : (∑ i ∈ (univ.erase a).erase b, averagePair w a b i) =
      ∑ i ∈ (univ.erase a).erase b, w i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact averagePair_other w (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      (Finset.mem_erase.mp hi).1
  rw [hs]
  ring

/-- Squared Euclidean norm, used only to select a balanced maximizer. -/
def squareSum [Fintype ι] (w : ι → ℝ) : ℝ := ∑ i, w i ^ 2

theorem squareSum_averagePair [Fintype ι] (w : ι → ℝ) {a b : ι} (hab : a ≠ b) :
    squareSum (averagePair w a b) = squareSum w - (w a - w b) ^ 2 / 2 := by
  unfold squareSum
  rw [sum_pair (fun i => averagePair w a b i ^ 2) hab,
    sum_pair (fun i => w i ^ 2) hab, averagePair_left w hab, averagePair_right]
  have hs : (∑ i ∈ (univ.erase a).erase b, averagePair w a b i ^ 2) =
      ∑ i ∈ (univ.erase a).erase b, w i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [averagePair_other w (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      (Finset.mem_erase.mp hi).1]
  rw [hs]
  ring

/-- Nonnegative weight vectors of a prescribed total. -/
def simplex (q : ℕ) (s : ℝ) : Set (Fin q → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = s}

theorem isCompact_simplex (q : ℕ) (s : ℝ) : IsCompact (simplex q s) := by
  have he : simplex q s = Set.Icc (fun _ => (0 : ℝ)) (fun _ => s) ∩
      {w : Fin q → ℝ | ∑ i, w i = s} := by
    ext w
    constructor
    · intro hw
      refine ⟨⟨hw.1, ?_⟩, hw.2⟩
      intro i
      calc
        w i ≤ ∑ a, w a := Finset.single_le_sum (fun a _ => hw.1 a) (Finset.mem_univ i)
        _ = s := hw.2
    · rintro ⟨⟨hzero, _⟩, hsum⟩
      exact ⟨hzero, hsum⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

/-- A continuous function which does not decrease under pair averaging
is maximized by the constant nonnegative vector with the same total. -/
theorem le_uniform_of_average (q : ℕ) (hq : 0 < q)
    (F : (Fin q → ℝ) → ℝ) (hF : Continuous F)
    (havg : ∀ w, (∀ i, 0 ≤ w i) → ∀ a b, a ≠ b → F w ≤ F (averagePair w a b))
    (w : Fin q → ℝ) (hw : ∀ i, 0 ≤ w i) :
    F w ≤ F (fun _ => (∑ i, w i) / (q : ℝ)) := by
  let s := ∑ i, w i
  have hwS : w ∈ simplex q s := ⟨hw, rfl⟩
  obtain ⟨v, hvS, hvmax⟩ := (isCompact_simplex q s).exists_isMaxOn
    ⟨w, hwS⟩ hF.continuousOn
  let K : Set (Fin q → ℝ) := simplex q s ∩ {u | F u = F v}
  have hK : IsCompact K := (isCompact_simplex q s).inter_right
    (isClosed_eq hF continuous_const)
  have hvK : v ∈ K := ⟨hvS, rfl⟩
  have hnorm : Continuous (squareSum : (Fin q → ℝ) → ℝ) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  obtain ⟨u, huK, humin⟩ := hK.exists_isMinOn ⟨v, hvK⟩ hnorm.continuousOn
  have hequal : ∀ a b, u a = u b := by
    intro a b
    by_cases hab : a = b
    · subst b; rfl
    have huavgS : averagePair u a b ∈ simplex q s := by
      refine ⟨averagePair_nonneg huK.1.1 a b, ?_⟩
      rw [sum_averagePair u hab]
      exact huK.1.2
    have huavgK : averagePair u a b ∈ K := by
      refine ⟨huavgS, le_antisymm (hvmax huavgS) ?_⟩
      calc
        F v = F u := huK.2.symm
        _ ≤ F (averagePair u a b) := havg u huK.1.1 a b hab
    have hn : squareSum u ≤ squareSum (averagePair u a b) := humin huavgK
    rw [squareSum_averagePair u hab] at hn
    nlinarith [sq_nonneg (u a - u b)]
  let i₀ : Fin q := ⟨0, hq⟩
  have hconst : u = fun _ => s / (q : ℝ) := by
    have hs : (q : ℝ) * u i₀ = s := by
      calc
        (q : ℝ) * u i₀ = ∑ i : Fin q, u i₀ := by simp
        _ = ∑ i : Fin q, u i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hequal i₀ i
        _ = s := huK.1.2
    have hqR : (q : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hq)
    funext i
    rw [hequal i i₀]
    apply (eq_div_iff hqR).mpr
    simpa [mul_comm] using hs
  calc
    F w ≤ F v := hvmax hwS
    _ = F u := huK.2.symm
    _ = F (fun _ => (∑ i, w i) / (q : ℝ)) := by rw [hconst]

/-- Maclaurin's upper bound for the elementary symmetric sum. -/
theorem elementary_le_uniform (q j : ℕ) (hq : 0 < q) (w : Fin q → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    elementary univ j w ≤ (Nat.choose q j : ℝ) * ((∑ i, w i) / (q : ℝ)) ^ j := by
  have h := le_uniform_of_average q hq (elementary univ j)
    (continuous_elementary univ j)
    (fun w hw a b hab => elementary_le_averagePair j hw hab) w hw
  simpa [elementary_const] using h

end RootBalance
end SingletonTransfer
