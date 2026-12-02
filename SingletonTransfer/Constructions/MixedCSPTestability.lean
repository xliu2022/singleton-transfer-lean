module

public import SingletonTransfer.Constructions.MixedCSPPaddingBounds
public import SingletonTransfer.Constructions.CSPTestability

/-! One actual assignment simultaneously nearly satisfies every bounded arity. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable

theorem exists_mixed_local_satisfiability_bound (h q : ℕ) (hh : 0 < h) (hq : 0 < q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ (V : Type u) [Fintype V] (C : MixedSystem h V (Fin q)),
      C.LocallySatisfiable M → ∃ σ : V → Fin q, C.violationDensity σ ≤ ε := by
  let δ : ℝ := ε/(4*((h : ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M₀,hM₀,hMtest⟩ := exists_local_satisfiability_bound h q hh hq hδ
  obtain ⟨N,hN⟩ := exists_nat_gt ((h : ℝ)^2/δ)
  let M := max M₀ N
  have hM : 0 < M := hM₀.trans_le (le_max_left _ _)
  refine ⟨M,hM,?_⟩
  intro V _ C hC
  by_cases hn : Fintype.card V ≤ M
  · obtain ⟨σ,hσ⟩ := hC.satisfies hn
    refine ⟨σ,?_⟩
    have hz : C.violationDensity σ = 0 := by
      unfold MixedSystem.violationDensity
      apply Finset.sum_eq_zero
      intro r _
      rw [(hσ r).violationCount_eq_zero,Nat.cast_zero,zero_div]
    rw [hz]
    exact hε.le
  · have hnNat : 0 < Fintype.card V := hM.trans (lt_of_not_ge hn)
    let : Nonempty V := Fintype.card_pos_iff.mp hnNat
    have hnR : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hnNat
    have hlocal : C.padded.LocallySatisfiable M₀ :=
      hC.padded.mono (le_max_left _ _)
    obtain ⟨σ,hσ⟩ := hMtest V C.padded hlocal
    have hpadded : (C.padded.violationCount σ : ℝ)/(Fintype.card V : ℝ)^h ≤ δ :=
      (div_le_iff₀ (pow_pos hnR _)).mpr hσ
    have hNV : (N : ℝ) < Fintype.card V := by
      exact_mod_cast ((le_max_right M₀ N).trans_lt (lt_of_not_ge hn))
    have hcollision : (h : ℝ)^2/Fintype.card V < δ := by
      apply (div_lt_iff₀ hnR).mpr
      have hs := (div_lt_iff₀ hδ).mp (hN.trans hNV)
      simpa only [mul_comm] using hs
    have hformula : δ*(4*((h : ℝ)+1)) = ε := by
      exact div_mul_cancel₀ ε (by positivity)
    refine ⟨σ,(C.violationDensity_le_padded σ).trans ?_⟩
    calc
      _ ≤ ((h : ℝ)+1)*(δ+δ) := mul_le_mul_of_nonneg_left
        (add_le_add hpadded hcollision.le) (by positivity)
      _ ≤ ε := by nlinarith only [hformula,hε]

end SingletonTransfer.FiniteCSP
