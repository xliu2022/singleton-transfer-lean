module

public import SingletonTransfer.Regularity.GeneralRankIterationBudget
public import SingletonTransfer.Regularity.RationalUnaryRegularityBound

/-! Executable rational energy, length, decoder and discard budgets for rank-source iteration. -/

@[expose] public section

namespace SingletonTransfer.Regularity

def rationalRankRepairedGain (k c : ℕ) (ν : ℚ) : ℚ :=
  (ν/((c : ℚ)+1))^2*(1/2 : ℚ)^(k+2)

theorem rationalRankRepairedGain_cast (k c : ℕ) (ν : ℚ) :
    (rationalRankRepairedGain k c ν : ℝ) = rankRepairedGain k c ν := by
  simp only [rationalRankRepairedGain,rankRepairedGain,Rat.cast_mul,Rat.cast_pow,
    Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat]

theorem rationalRankRepairedGain_pos (k c : ℕ) {ν : ℚ} (hν : 0 < ν) :
    0 < rationalRankRepairedGain k c ν := by
  unfold rationalRankRepairedGain
  exact mul_pos (sq_pos_of_pos (div_pos hν (by positivity))) (pow_pos (by norm_num) _)

def rationalRankIterationLength (k c : ℕ) (ν : ℚ) : ℕ :=
  rationalEnergyStepCount c (rationalRankRepairedGain k c ν)

def rationalRankRepairTolerance (k c : ℕ) (ν : ℚ) : ℚ :=
  (2*rationalRankRepairedGain k c ν)/(4*(2*(c : ℚ)*k+1))

def rationalRankMinClasses (k c : ℕ) (ν : ℚ) : ℕ :=
  max (rationalEnergyStepCount (4*(2*(c : ℚ)*k.choose 2+1)) (2*rationalRankRepairedGain k c ν))
    (max k (2*k.choose 2))

def rationalRankDiscardTolerance (k c : ℕ) (ν ρ : ℚ) : ℚ :=
  min (1/2) ((min (1/4) (ρ/2))/((rationalRankIterationLength k c ν : ℚ)+1))

theorem rational_linear_repair_budget (A B gain : ℚ)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hg : 0 < gain)
    (m₀ : ℕ) (hm₀pos : 0 < m₀) (hlarge₀ : 4*(B+1) < gain*m₀) :
    0 < gain/(4*(A+1)) ∧ ∀ m : ℕ, m₀ ≤ m →
      A*(gain/(4*(A+1)))+B/(m : ℚ) ≤ gain/2 := by
  refine ⟨by positivity,?_⟩
  intro m hm
  have hmpos : (0 : ℚ) < m := Nat.cast_pos.mpr (hm₀pos.trans_le hm)
  have hlarge : 4*(B+1) < gain*m :=
    hlarge₀.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hg.le)
  have hfirst : A*(gain/(4*(A+1))) ≤ gain/4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < 4*(A+1))).mpr
    nlinarith only [hg]
  have hsecond : B/(m : ℚ) ≤ gain/4 := by
    apply (div_le_iff₀ hmpos).mpr
    nlinarith only [hlarge]
  linarith only [hfirst,hsecond]

theorem rationalRankIterationBudget_spec (k c : ℕ) {ν ρ : ℚ} (hν : 0 < ν) (hρ : 0 < ρ) :
    let L := rationalRankIterationLength k c ν
    let m₀ := rationalRankMinClasses k c ν
    let ξ := rationalRankRepairTolerance k c ν
    let ε := rationalRankDiscardTolerance k c ν ρ
    0 < L ∧ 0 < m₀ ∧ k ≤ m₀ ∧ 2*k.choose 2 ≤ m₀ ∧
      0 < ξ ∧ 0 < ε ∧ ε < 1 ∧
      (L : ℚ)*ε < min (1/4) (ρ/2) ∧
      (c : ℚ) < rationalRankRepairedGain k c ν*L ∧
      ∀ m : ℕ, m₀ ≤ m →
        2*c*((k : ℚ)*ξ+(k.choose 2 : ℚ)/m) ≤ rationalRankRepairedGain k c ν := by
  let g := rationalRankRepairedGain k c ν
  have hg : 0 < g := rationalRankRepairedGain_pos k c hν
  let A : ℚ := 2*c*k
  let B : ℚ := 2*c*k.choose 2
  let m₁ := rationalEnergyStepCount (4*(B+1)) (2*g)
  have hm₁ : 0 < m₁ := Nat.succ_pos _
  have hlarge : 4*(B+1) < 2*g*(m₁ : ℚ) := by
    have hh := Nat.lt_floor_add_one ((4*(B+1))/(2*g))
    have hf : (4*(B+1))/(2*g) < (m₁ : ℚ) := by
      simpa only [m₁,rationalEnergyStepCount,Nat.cast_add,Nat.cast_one] using hh
    simpa only [mul_comm] using (div_lt_iff₀ (by positivity : (0 : ℚ) < 2*g)).mp hf
  obtain ⟨hξ,hbudget⟩ := rational_linear_repair_budget A B (2*g)
    (by positivity) (by positivity) (by positivity) m₁ hm₁ hlarge
  let L := rationalRankIterationLength k c ν
  have hL : 0 < L := Nat.succ_pos _
  have hcap : (c : ℚ) < g*L := by
    have hh := Nat.lt_floor_add_one ((c : ℚ)/g)
    have hf : (c : ℚ)/g < (L : ℚ) := by
      simpa only [L,rationalRankIterationLength,rationalEnergyStepCount,g,
        Nat.cast_add,Nat.cast_one] using hh
    simpa only [mul_comm] using (div_lt_iff₀ hg).mp hf
  let α : ℚ := min (1/4) (ρ/2)
  have hα : 0 < α := lt_min (by norm_num) (by positivity)
  let ε : ℚ := rationalRankDiscardTolerance k c ν ρ
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hα (by positivity))
  have hεone : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsum : (L : ℚ)*ε < α := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (1/2 : ℚ) (α/((L : ℚ)+1)))
      (Nat.cast_nonneg L)
    apply hh.trans_lt
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : (0 : ℚ) < (L : ℚ)+1)).mpr
    nlinarith only [hα]
  refine ⟨hL,hm₁.trans_le (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),hξ,hε,hεone,hsum,hcap,?_⟩
  intro m hm
  have hb := hbudget m ((le_max_left _ _).trans hm)
  change 2*(c : ℚ)*((k : ℚ)*(2*g/(4*(A+1)))+(k.choose 2 : ℚ)/m) ≤ g
  have heq : 2*(c : ℚ)*((k : ℚ)*(2*g/(4*(A+1)))+(k.choose 2 : ℚ)/m) =
      A*(2*g/(4*(A+1)))+B/(m : ℚ) := by dsimp only [A,B]; ring
  rw [heq]
  exact hb.trans_eq (by ring)

end SingletonTransfer.Regularity
