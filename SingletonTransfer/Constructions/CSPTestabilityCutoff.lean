module

public import SingletonTransfer.Constructions.CSPTestabilityParameters

/-! Fine-cell floors and one uniform finite host cutoff after regularization. -/

@[expose] public section

namespace SingletonTransfer.FiniteCSP

theorem exists_collision_cutoff (J : ℕ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∃ M : ℕ, 0 < M ∧ J ≤ M ∧ ∀ n : ℕ, M ≤ n →
      (J : ℝ)^2 * (1 / (α*n)) < r/2 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max (J : ℝ) (2*(J : ℝ)^2/(α*r)))
  have hJM : J < M := Nat.cast_lt.mp ((le_max_left _ _).trans_lt hM)
  refine ⟨M, (Nat.zero_le J).trans_lt hJM, hJM.le, ?_⟩
  intro n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr ((Nat.zero_le J).trans_lt (hJM.trans_le hn))
  have hquot : 2*(J : ℝ)^2/(α*r) < n :=
    ((le_max_right _ _).trans_lt hM).trans_le (Nat.cast_le.mpr hn)
  have hmul := (div_lt_iff₀ (mul_pos hα hr)).mp hquot
  rw [mul_one_div]
  apply (div_lt_iff₀ (mul_pos hα hnR)).mpr
  nlinarith only [hmul]

namespace TestabilityParameters

variable {k q : ℕ} {ε : ℝ} (P : TestabilityParameters k q ε)

noncomputable def fineFloor (U t : ℕ) : ℝ := P.κ t / (8*((U : ℝ)+1))

theorem fineFloor_pos (U t : ℕ) : 0 < P.fineFloor U t :=
  div_pos (P.κ_pos t) (by positivity)

theorem fineFloor_budget {U u : ℕ} (hu : u ≤ U) (t : ℕ) :
    (u : ℝ) * P.fineFloor U t / P.κ t ≤ 1/8 := by
  have he : P.fineFloor U t * (8*((U : ℝ)+1)) = P.κ t :=
    div_mul_cancel₀ _ (by positivity)
  have hs := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu : (u : ℝ) ≤ U)
    (P.fineFloor_pos U t).le
  apply (div_le_iff₀ (P.κ_pos t)).mpr
  nlinarith only [he,hs,P.fineFloor_pos U t]

theorem counting_margin (t m : ℕ) (hm : m ≤ liftClauseBound k q t) :
    P.τ ^ liftClauseBound k q t / 2 ≤ P.τ ^ m - (m : ℝ)*P.δ t := by
  have hδ := (le_div_iff₀
    (show 0 < 4*((liftClauseBound k q t : ℝ)+1) by positivity)).mp (P.counting_budget t)
  have hmR : (m : ℝ) ≤ liftClauseBound k q t := Nat.cast_le.mpr hm
  have hcost := mul_le_mul_of_nonneg_right hmR (P.δ_pos t).le
  have hpow := pow_le_pow_of_le_one P.τ_pos.le P.τ_le_one hm
  have hpos := pow_pos P.τ_pos (liftClauseBound k q t)
  nlinarith only [hδ,hcost,hpow,hpos,P.δ_pos t]

/-- One cutoff serves all coarse sizes allowed by the regularity bound,
all actual clause counts, and every larger host. -/
theorem exists_uniform_cutoff (U : ℕ) :
    ∃ M : ℕ, P.initialSize ≤ M ∧ 0 < M ∧
      ∀ t : ℕ, t ≤ U → liftVertexBound k q t ≤ M ∧
        ∀ n : ℕ, M ≤ n → ∀ m : ℕ, m ≤ liftClauseBound k q t →
          (liftVertexBound k q t : ℝ)^2 * (1 / (P.fineFloor U t * n)) <
            P.τ ^ m - (m : ℝ)*P.δ t := by
  classical
  have hex (i : Fin (U+1)) := exists_collision_cutoff (liftVertexBound k q i.val)
    (P.fineFloor_pos U i.val) (pow_pos P.τ_pos (liftClauseBound k q i.val))
  choose N hNpos hNJ hN using hex
  let M := max P.initialSize ((Finset.univ.sup N)+1)
  have hsize : P.initialSize ≤ M := le_max_left _ _
  refine ⟨M,hsize,P.initialSize_pos.trans_le hsize,?_⟩
  intro t ht
  let i : Fin (U+1) := ⟨t,by omega⟩
  have hNM : N i ≤ M :=
    (Finset.le_sup (Finset.mem_univ i)).trans
      ((Nat.le_succ _).trans (le_max_right _ _))
  refine ⟨(hNJ i).trans hNM,?_⟩
  intro n hn m hm
  exact (hN i n (hNM.trans hn)).trans_le (P.counting_margin t m hm)

end TestabilityParameters
end SingletonTransfer.FiniteCSP
