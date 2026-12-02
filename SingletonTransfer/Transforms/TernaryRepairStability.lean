module

public import SingletonTransfer.Transforms.TernaryRepairConditions
public import SingletonTransfer.Transforms.TernaryMassStability

/-!
# A uniform tolerance for all numerical root-extension conditions

The data density remains a variable in the compact domain. Every required
condition has been proved strict at the unique optimum, so the tolerance
is chosen before that density and before any weighted palette.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open scoped BigOperators

def ternaryRepairDomain (q : ℕ) (κ : ℝ) :
    Set ((ℝ × ℝ × (Fin q → ℝ)) × ℝ × ℝ) :=
  (ternaryMassDomain q ∩ {x | x.1 ≤ 1 - κ}) ×ˢ
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

def ternaryRepairDeficit (q : ℕ) (x : (ℝ × ℝ × (Fin q → ℝ)) × ℝ × ℝ) : ℝ :=
  max (ternaryMassDeficit q x.1) (max x.2.1 x.2.2)

theorem isCompact_ternaryRepairDomain (q : ℕ) (κ : ℝ) :
    IsCompact (ternaryRepairDomain q κ) :=
  ((isCompact_ternaryMassDomain q).inter_right
    (isClosed_le continuous_fst continuous_const)).prod (isCompact_Icc.prod isCompact_Icc)

theorem continuous_ternaryRepairDeficit (q : ℕ) : Continuous (ternaryRepairDeficit q) :=
  ((continuous_ternaryMassDeficit q).comp continuous_fst).max
    (continuous_snd.fst.max continuous_snd.snd)

theorem isOpen_ternaryRootRepairConditions (q : ℕ) (κ ζ e : ℝ) :
    IsOpen {x : (ℝ × ℝ × (Fin q → ℝ)) × ℝ × ℝ |
      TernaryRootRepairConditions q κ ζ e x.1.1 x.1.2.2 x.2.1 x.2.2} := by
  have hphi : Continuous (fun x : (ℝ × ℝ × (Fin q → ℝ)) × ℝ × ℝ => phi q 3 x.1.1) :=
    (continuous_phi q 3).comp continuous_fst.fst
  unfold TernaryRootRepairConditions rootLinkAvailable dataLinkMixedAvailable
  simp only [Set.ofPred_and, Set.ofPred_forall]
  repeat' first
    | apply IsOpen.inter
    | apply isOpen_iInter_of_finite; intro i
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

theorem ternaryRepairConditions_of_deficit_nonpos (q : ℕ) (hq : 5 ≤ q)
    {κ ζ e : ℝ} (hκ : 0 < κ) (hζ : 0 < ζ) (he : 0 < e)
    {x : (ℝ × ℝ × (Fin q → ℝ)) × ℝ × ℝ}
    (hx : x ∈ ternaryRepairDomain q κ) (hf : ternaryRepairDeficit q x ≤ 0) :
    TernaryRootRepairConditions q κ ζ e x.1.1 x.1.2.2 x.2.1 x.2.2 := by
  rcases x with ⟨⟨a, s, v⟩, z, ε⟩
  obtain ⟨⟨hmass, haκ⟩, hz, hε⟩ := hx
  obtain ⟨ha, hs, hv, hcross, hsum⟩ := hmass
  obtain ⟨hdef, hzε⟩ := max_le_iff.mp hf
  obtain ⟨hz0, hε0⟩ := max_le_iff.mp hzε
  have hzEq : z = 0 := hz0.antisymm hz.1
  have hεEq : ε = 0 := hε0.antisymm hε.1
  obtain ⟨hr, hd⟩ := max_le_iff.mp hdef
  have hroot : phi q 3 a ≤ ternaryRootDegree q (∑ i, v i) := by
    change phi q 3 a - ternaryRootDegree q (∑ i, v i) ≤ 0 at hr
    linarith only [hr]
  have hdata : phi q 3 a ≤ 1 - (∑ i, v i ^ 2) - (1 - a) * (1 - ∑ i, v i) ^ 2 := by
    change phi q 3 a - (1 - (∑ i, v i ^ 2) - (1 - a) * (1 - ∑ i, v i) ^ 2) ≤ 0 at hd
    linarith only [hd]
  obtain ⟨_, hvEq⟩ := eq_ternary_balance_of_mass_bounds q hq ha.2 hs hcross v hv.1 hsum
    hroot hdata
  have hfun : v = fun _ => s / q := funext hvEq
  change TernaryRootRepairConditions q κ ζ e a v z ε
  rw [hfun, hzEq, hεEq]
  exact ternaryRootRepairConditions_at_balance q hq hκ hζ he haκ hs hcross

/-- Uniformity includes the original deficient capacity, so the final
finite witness parameters do not depend on knowing its value. -/
theorem exists_uniform_ternary_repair_stability (q : ℕ) (hq : 5 ≤ q)
    {κ ζ e : ℝ} (hκ : 0 < κ) (hζ : 0 < ζ) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ a s : ℝ, a ∈ Set.Icc (0 : ℝ) (1 - κ) →
        s ∈ Set.Icc (0 : ℝ) 1 → ternaryDegreeGap q a s = 0 →
        ∀ v : Fin q → ℝ, (∀ i, 0 ≤ v i) → (∑ i, v i) ≤ 1 →
        ∀ z ε : ℝ, z ∈ Set.Icc (0 : ℝ) δ → ε ∈ Set.Icc (0 : ℝ) δ →
          phi q 3 a - ε ≤ ternaryRootDegree q (∑ i, v i) →
          phi q 3 a - ε ≤ 1 - (∑ i, v i ^ 2) - (1 - a) * (1 - ∑ i, v i) ^ 2 →
          TernaryRootRepairConditions q κ ζ e a v z ε := by
  obtain ⟨d, hd, hdspec⟩ := exists_uniform_compact_open_stability
    (isCompact_ternaryRepairDomain q κ) (isOpen_ternaryRootRepairConditions q κ ζ e)
    (continuous_ternaryRepairDeficit q)
    (fun x hx hf => ternaryRepairConditions_of_deficit_nonpos q hq hκ hζ he hx hf)
  let δ := min d (1 / 2)
  have hδ : 0 < δ := lt_min hd (by norm_num)
  have hδd : δ ≤ d := min_le_left _ _
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  refine ⟨δ, hδ, hδhalf, ?_⟩
  intro a s ha hs hcross v hv hsum z ε hz hε hroot hdata
  have ha1 : a ≤ 1 := by linarith only [ha.2, hκ]
  have hvone (i : Fin q) : v i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)).trans hsum
  have hx : ((a, s, v), z, ε) ∈ ternaryRepairDomain q κ :=
    ⟨⟨⟨⟨ha.1, ha1⟩, hs, ⟨hv, hvone⟩, hcross, hsum⟩, ha.2⟩,
      ⟨hz.1, by linarith only [hz.2, hδhalf]⟩,
      ⟨hε.1, by linarith only [hε.2, hδhalf]⟩⟩
  have hf : ternaryRepairDeficit q ((a, s, v), z, ε) ≤ d := by
    apply max_le
    · apply max_le
      · change phi q 3 a - ternaryRootDegree q (∑ i, v i) ≤ d
        linarith only [hroot, hε.2, hδd]
      · change phi q 3 a - (1 - (∑ i, v i ^ 2) - (1 - a) * (1 - ∑ i, v i) ^ 2) ≤ d
        linarith only [hdata, hε.2, hδd]
    · exact max_le (hz.2.trans hδd) (hε.2.trans hδd)
  exact hdspec ((a, s, v), z, ε) hx hf

end SingletonTransfer
