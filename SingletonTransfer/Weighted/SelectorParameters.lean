module

public import SingletonTransfer.Weighted.MomentNumeric
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.FieldSimp

/-!
# The explicit parameters of the palette product lemma

All estimates used by the selector are derived from the manuscript's single
lower bound `q ≥ Q(k,h)`. The correction and density threshold are those
already used in the moment estimates.
-/

@[expose] public section

namespace SingletonTransfer.SelectorParameters

def c (k : ℕ) : ℝ := k.choose 2

def K (k : ℕ) : ℝ := 3 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) * c k

noncomputable def eta (k : ℕ) : ℝ :=
  min ((2 : ℝ) ^ (-8 * (k : ℝ) ^ 2 - 4)) (1 / (16 * (1 + 12 * K k)))

noncomputable def m0 (k : ℕ) : ℝ := eta k ^ 2 / (16 * K k ^ 2)

noncomputable def t (k h : ℕ) : ℕ := ⌈(h : ℝ) / eta k⌉₊

def a0 (k : ℕ) : ℝ := MomentBounds.correction k + c k + 2

noncomputable def Qbound (k h : ℕ) : ℝ :=
  max (2 * c k) (max (2 * MomentBounds.correction k)
    (max (((k - 1) * (k - 2) + 1 : ℕ) : ℝ)
    (max (K k) (max (24 * K k ^ 2 / eta k)
    (max (16 * K k ^ 4 / eta k ^ 3)
    (max (2 * c k * (t k h : ℝ) ^ (k + 1))
    (max (2 * c k * a0 k ^ 2) (max (2 * a0 k ^ k) (2 * a0 k)))))))))

noncomputable def Q (k h : ℕ) : ℕ := ⌈Qbound k h⌉₊

noncomputable def rho (k q : ℕ) : ℝ := K k / (q : ℝ)

noncomputable def eps (k q : ℕ) : ℝ := K k / (3 * (q : ℝ))

/-- The ten original bounds, recovered together from the rounded maximum. -/
structure Bounds (k h q : ℕ) : Prop where
  pair : 2 * c k ≤ (q : ℝ)
  correction : 2 * MomentBounds.correction k ≤ (q : ℝ)
  degree : (((k - 1) * (k - 2) + 1 : ℕ) : ℝ) ≤ (q : ℝ)
  mixing : K k ≤ (q : ℝ)
  heavy : 24 * K k ^ 2 / eta k ≤ (q : ℝ)
  error : 16 * K k ^ 4 / eta k ^ 3 ≤ (q : ℝ)
  clique : 2 * c k * (t k h : ℝ) ^ (k + 1) ≤ (q : ℝ)
  samplingSquare : 2 * c k * a0 k ^ 2 ≤ (q : ℝ)
  samplingPower : 2 * a0 k ^ k ≤ (q : ℝ)
  samplingLinear : 2 * a0 k ≤ (q : ℝ)

theorem bounds {k h q : ℕ} (hq : Q k h ≤ q) : Bounds k h q := by
  have hb : Qbound k h ≤ (q : ℝ) := Nat.ceil_le.mp hq
  simp only [Qbound, max_le_iff] at hb
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2⟩

theorem c_pos {k : ℕ} (hk : 3 ≤ k) : 0 < c k := by
  exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

theorem one_le_c {k : ℕ} (hk : 3 ≤ k) : 1 ≤ c k := by
  unfold c
  exact_mod_cast (Nat.succ_le_iff.mpr (Nat.choose_pos (by omega : 2 ≤ k)))

theorem K_nonneg (k : ℕ) : 0 ≤ K k := by unfold K c; positivity

theorem K_pos {k : ℕ} (hk : 3 ≤ k) : 0 < K k := by
  have hc := c_pos hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hp0 : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  unfold K
  positivity

theorem one_le_K {k : ℕ} (hk : 3 ≤ k) : 1 ≤ K k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hp1 : (1 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
  have hprod := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hk1 hp1) (one_le_c hk)
  unfold K
  nlinarith only [hprod]

theorem eta_pos (k : ℕ) : 0 < eta k := by
  unfold eta
  apply lt_min
  · exact Real.rpow_pos_of_pos (by norm_num) _
  · have hK := K_nonneg k
    positivity

theorem eta_le_sixteenth (k : ℕ) : eta k ≤ 1 / 16 := by
  have hK := K_nonneg k
  have hd : 0 < 16 * (1 + 12 * K k) := by positivity
  calc
    eta k ≤ 1 / (16 * (1 + 12 * K k)) := min_le_right _ _
    _ ≤ 1 / 16 := (div_le_iff₀ hd).mpr (by nlinarith only [hK])

theorem eta_le_one (k : ℕ) : eta k ≤ 1 :=
  (eta_le_sixteenth k).trans (by norm_num)

theorem eta_le_half (k : ℕ) : eta k ≤ 1 / 2 :=
  (eta_le_sixteenth k).trans (by norm_num)

theorem m0_pos {k : ℕ} (hk : 3 ≤ k) : 0 < m0 k := by
  unfold m0
  exact div_pos (sq_pos_of_pos (eta_pos k)) (mul_pos (by norm_num) (sq_pos_of_pos (K_pos hk)))

theorem q_pos_real {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) : 0 < (q : ℝ) :=
  MomentBounds.q_pos_of_pair_bound (by omega) (bounds hq).pair

theorem q_pos {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) : 0 < q :=
  Nat.cast_pos.mp (q_pos_real hk hq)

theorem rho_pos {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) : 0 < rho k q :=
  div_pos (K_pos hk) (q_pos_real hk hq)

theorem rho_le_one {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) : rho k q ≤ 1 :=
  (div_le_iff₀ (q_pos_real hk hq)).mpr (by simpa only [one_mul] using (bounds hq).mixing)

theorem eps_pos {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) : 0 < eps k q :=
  div_pos (K_pos hk) (mul_pos (by norm_num) (q_pos_real hk hq))

theorem eps_le_third {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) : eps k q ≤ 1 / 3 := by
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) (q_pos_real hk hq))).mpr
  nlinarith only [(bounds hq).mixing]

theorem three_mul_eps (k q : ℕ) : 3 * eps k q = rho k q := by
  unfold eps rho
  ring

theorem q_mul_rho {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) :
    (q : ℝ) * rho k q = K k := by
  unfold rho
  field_simp [(q_pos_real hk hq).ne']

theorem threshold_gt_half {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) :
    (1 / 2 : ℝ) < MomentBounds.threshold k (q : ℝ) :=
  MomentBounds.threshold_gt_half (by omega) (bounds hq).pair

theorem threshold_nonneg {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) :
    0 ≤ MomentBounds.threshold k (q : ℝ) :=
  (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (threshold_gt_half hk hq).le

theorem density_deficit_lt {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q)
    {L : ℝ} (hL : MomentBounds.threshold k (q : ℝ) < L) :
    1 - L < c k / (q : ℝ) := by
  have hA : 0 < MomentBounds.correction k / (q : ℝ) ^ 2 :=
    div_pos (MomentBounds.correction_pos k) (sq_pos_of_pos (q_pos_real hk hq))
  unfold MomentBounds.threshold at hL
  change 1 - L < (k.choose 2 : ℝ) / (q : ℝ)
  linarith

theorem kernel_deficit_le {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q)
    {L : ℝ} (hL : MomentBounds.threshold k (q : ℝ) < L) :
    (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - L) ≤ eps k q := by
  have hmul := mul_le_mul_of_nonneg_left (density_deficit_lt hk hq hL).le
    (by positivity : (0 : ℝ) ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ))
  calc
    _ ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (c k / (q : ℝ)) := hmul
    _ = eps k q := by unfold eps K; ring

theorem two_mul_h_le_t (k h : ℕ) : 2 * h ≤ t k h := by
  have ht : (h : ℝ) / eta k ≤ (t k h : ℝ) := Nat.le_ceil _
  have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
  have hm := mul_le_mul_of_nonneg_left (eta_le_half k) hh
  have hdiv : 2 * (h : ℝ) ≤ (h : ℝ) / eta k :=
    (le_div_iff₀ (eta_pos k)).mpr (by nlinarith only [hm])
  exact_mod_cast hdiv.trans ht

theorem k_le_t {k h : ℕ} (hh : k ≤ h) : k ≤ t k h :=
  hh.trans ((by omega : h ≤ 2 * h).trans (two_mul_h_le_t k h))

theorem t_pos {k h : ℕ} (hk : 3 ≤ k) (hh : k ≤ h) : 0 < t k h := by
  have h := k_le_t hh
  omega

theorem outside_mass_lt_eta {k h : ℕ} (hk : 3 ≤ k) (hh : k ≤ h) :
    ((h : ℝ) - 1) / (t k h : ℝ) < eta k := by
  have ht : (h : ℝ) / eta k ≤ (t k h : ℝ) := Nat.le_ceil _
  have hmul : (h : ℝ) ≤ (t k h : ℝ) * eta k := (div_le_iff₀ (eta_pos k)).mp ht
  apply (div_lt_iff₀ (Nat.cast_pos.mpr (t_pos hk hh))).mpr
  nlinarith only [hmul]

theorem heavy_condition {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) :
    24 * rho k q ^ 2 ≤ eta k / (q : ℝ) := by
  have hqr := q_pos_real hk hq
  have hnum : 24 * K k ^ 2 ≤ eta k * (q : ℝ) := by
    have hb := (div_le_iff₀ (eta_pos k)).mp (bounds hq).heavy
    nlinarith only [hb]
  calc
    24 * rho k q ^ 2 = (24 * K k ^ 2) / (q : ℝ) ^ 2 := by unfold rho; ring
    _ ≤ (eta k * (q : ℝ)) / (q : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = eta k / (q : ℝ) := by field_simp [hqr.ne']

/-- Every heavy fibre has a section of measure at least the fixed `m0`. -/
theorem heavy_section_lower {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q)
    {α : ℝ} (hα : eta k / (q : ℝ) < α) :
    m0 k ≤ (1 / 4 : ℝ) * (α / rho k q) ^ (3 / 2 : ℝ) := by
  have hqr := q_pos_real hk hq
  have hK := K_pos hk
  have hratio : 0 < eta k / K k := div_pos (eta_pos k) hK
  have hratio1 : eta k / K k ≤ 1 :=
    (div_le_iff₀ hK).mpr (by simpa only [one_mul] using (eta_le_one k).trans (one_le_K hk))
  have hsquare : (eta k / K k) ^ 2 ≤ (eta k / K k) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hratio hratio1
      (by norm_num : (3 / 2 : ℝ) ≤ 2)
  have hrat : eta k / K k ≤ α / rho k q := by
    calc
      eta k / K k = (eta k / (q : ℝ)) / rho k q := by
        unfold rho
        field_simp [hqr.ne', hK.ne']
      _ ≤ α / rho k q := div_le_div_of_nonneg_right hα.le (rho_pos hk hq).le
  have hpow := Real.rpow_le_rpow hratio.le hrat (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hp0 := Real.rpow_nonneg hratio.le (3 / 2 : ℝ)
  calc
    m0 k = (eta k / K k) ^ 2 / 16 := by unfold m0; ring
    _ ≤ (1 / 4 : ℝ) * (eta k / K k) ^ (3 / 2 : ℝ) := by
      nlinarith only [hsquare, hp0]
    _ ≤ (1 / 4 : ℝ) * (α / rho k q) ^ (3 / 2 : ℝ) := by
      nlinarith only [hpow]

theorem q_mul_error_le_eta {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) :
    (q : ℝ) * (rho k q ^ 2 / m0 k) ≤ eta k := by
  have hqr := q_pos_real hk hq
  have hη := eta_pos k
  have hK := K_pos hk
  have hb := (div_le_iff₀ (pow_pos hη 3)).mp (bounds hq).error
  calc
    (q : ℝ) * (rho k q ^ 2 / m0 k) =
        (16 * K k ^ 4) / (eta k ^ 2 * (q : ℝ)) := by
      unfold rho m0
      field_simp [hqr.ne', hη.ne', hK.ne']
    _ ≤ eta k := (div_le_iff₀ (mul_pos (sq_pos_of_pos hη) hqr)).mpr (by
      nlinarith only [hb])

theorem three_eta_lt_budget (k : ℕ) :
    3 * eta k < (2 : ℝ) ^ (-8 * (k : ℝ) ^ 2) := by
  have hη : eta k ≤ (2 : ℝ) ^ (-8 * (k : ℝ) ^ 2 - 4) := min_le_left _ _
  have heq : (2 : ℝ) ^ (-8 * (k : ℝ) ^ 2 - 4) =
      (2 : ℝ) ^ (-8 * (k : ℝ) ^ 2) / 16 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [heq] at hη
  have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-8 * (k : ℝ) ^ 2)
  nlinarith only [hη, hp]

theorem eta_mul_cofactor_le (k : ℕ) : eta k * (1 + 12 * K k) ≤ 1 / 16 := by
  have hK := K_nonneg k
  have hd : 0 < 16 * (1 + 12 * K k) := by positivity
  have hη : eta k ≤ 1 / (16 * (1 + 12 * K k)) := min_le_right _ _
  have hm := (le_div_iff₀ hd).mp hη
  nlinarith only [hm]

theorem eta_mul_q_rho_le {k h q : ℕ} (hk : 3 ≤ k) (hq : Q k h ≤ q) :
    eta k * (1 + 12 * (q : ℝ) * rho k q) ≤ 1 / 16 := by
  rw [mul_assoc 12 (q : ℝ) (rho k q), q_mul_rho hk hq]
  exact eta_mul_cofactor_le k

theorem factorial_mul_choose_le_pow (k n : ℕ) :
    (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
  have hn : k.factorial * n.choose k ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  exact_mod_cast hn

/-- The clique failure coefficient is already strictly below one half. -/
theorem clique_failure_lt_half {k h q : ℕ} (hk : 3 ≤ k) (hh : k ≤ h)
    (hq : Q k h ≤ q) {L : ℝ} (hL : MomentBounds.threshold k (q : ℝ) < L) :
    (k.factorial : ℝ) * (t k h : ℝ) * ((t k h).choose k : ℝ) * (1 - L) < 1 / 2 := by
  have ht : 0 < (t k h : ℝ) := Nat.cast_pos.mpr (t_pos hk hh)
  have hchoose : (0 : ℝ) < (t k h).choose k := Nat.cast_pos.mpr (Nat.choose_pos (k_le_t hh))
  have hcoeff : 0 < (k.factorial : ℝ) * (t k h : ℝ) * ((t k h).choose k : ℝ) := by
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  have hupper : (k.factorial : ℝ) * (t k h : ℝ) * ((t k h).choose k : ℝ) ≤
      (t k h : ℝ) ^ (k + 1) := by
    calc
      _ = (t k h : ℝ) * ((k.factorial : ℝ) * ((t k h).choose k : ℝ)) := by ring
      _ ≤ (t k h : ℝ) * (t k h : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (factorial_mul_choose_le_pow k (t k h)) ht.le
      _ = (t k h : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  calc
    _ < (k.factorial : ℝ) * (t k h : ℝ) * ((t k h).choose k : ℝ) *
        (c k / (q : ℝ)) := mul_lt_mul_of_pos_left (density_deficit_lt hk hq hL) hcoeff
    _ ≤ (t k h : ℝ) ^ (k + 1) * (c k / (q : ℝ)) :=
      mul_le_mul_of_nonneg_right hupper (div_pos (c_pos hk) (q_pos_real hk hq)).le
    _ = c k * (t k h : ℝ) ^ (k + 1) / (q : ℝ) := by ring
    _ ≤ 1 / 2 := (div_le_iff₀ (q_pos_real hk hq)).mpr (by
      nlinarith only [(bounds hq).clique])

theorem clique_failure_lt_one {k h q : ℕ} (hk : 3 ≤ k) (hh : k ≤ h)
    (hq : Q k h ≤ q) {L : ℝ} (hL : MomentBounds.threshold k (q : ℝ) < L) :
    (k.factorial : ℝ) * (t k h : ℝ) * ((t k h).choose k : ℝ) * (1 - L) < 1 :=
  (clique_failure_lt_half hk hh hq hL).trans (by norm_num)

end SingletonTransfer.SelectorParameters
