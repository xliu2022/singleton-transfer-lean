module

public import SingletonTransfer.Structure.TemplateJoinRealization
public import SingletonTransfer.Structure.TemplateEdit
public import SingletonTransfer.Structure.JoinDensity

/-! Joined template realizations agree asymptotically with the actual rounded joins. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.FiniteWeightedTemplate

open KGraph Palette WeightedKernel Filter
open scoped BigOperators Topology

attribute [local instance] Classical.propDecidable

variable {k q n : ℕ}

theorem pushWeight_equiv_apply {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (x : V → ℝ) (v : V) : pushWeight e x (e v) = x v := by
  simp only [pushWeight, Finset.sum_filter, e.injective.eq_iff]
  simp

theorem pushWeight_sum_map {V U : Type*} [Fintype V] [Fintype U]
    (f : V → U) (x : V → ℝ) (y : Fin q → ℝ) :
    pushWeight (Sum.map f id) (Sum.elim x y) = Sum.elim (pushWeight f x) y := by
  funext c
  cases c with
  | inl u => simp [pushWeight, Finset.sum_filter, Fintype.sum_sum_type]
  | inr r => simp [pushWeight, Finset.sum_filter, Fintype.sum_sum_type]

theorem pushWeight_constant_rescale {V : Type*} [Fintype V]
    (f : Fin n → V) (N : ℕ) (hn : 0 < n) :
    pushWeight f (fun _ => (1 : ℝ) / N) =
      fun v => ((n : ℝ) / N) * pushWeight f (uniformFinWeight n) v := by
  funext v
  simp only [pushWeight, uniformFinWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem pushWeight_roundedJoinLabel (T : FiniteWeightedTemplate k)
    (q : ℕ) (w b : ℝ) (l : Fin n → Fin T.classCount) (hn : 0 < n) :
    pushWeight (T.roundedJoinLabel q w b l) (uniformFinWeight (roundedJoinOrder q w b n)) =
      (Sum.elim
        (fun c => ((n : ℝ) / roundedJoinOrder q w b n) * pushWeight l (uniformFinWeight n) c)
        (fun _ : Fin q => (roundedRootSize w b n : ℝ) / roundedJoinOrder q w b n)) ∘
          finSumFinEquiv.symm := by
  have he := pushWeight_equiv_uniform (roundedJoinEquiv q w b n).symm
  simp only [Fintype.card_fin, card_roundedJoinVertex] at he
  unfold roundedJoinLabel
  rw [pushWeight_comp]
  change pushWeight (T.joinLabel l)
    (pushWeight (roundedJoinEquiv q w b n).symm
      (fun _ => (1 : ℝ) / roundedJoinOrder q w b n)) = _
  rw [he]
  unfold joinLabel
  rw [pushWeight_comp, pushWeight_comp]
  have hj := pushWeight_joinCollapse_uniform (D := Fin n)
    (R := fun _ : Fin q => Fin (roundedRootSize w b n))
  simp only [card_roundedJoinVertex, Fintype.card_fin] at hj
  rw [hj, pushWeight_sum_map, pushWeight_constant_rescale l _ hn]
  funext c
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective c
  rw [pushWeight_equiv_apply]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem tendsto_roundedJoinLabel_proportions (T : FiniteWeightedTemplate k)
    (q : ℕ) {w b : ℝ} (hw : 0 < w) (hb : 0 < b) (hmass : b + q * w = 1)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (l : (j : ℕ) → Fin (n j) → Fin T.classCount)
    (hl : ∀ c, Tendsto (fun j => pushWeight (l j) (uniformFinWeight (n j)) c)
      atTop (nhds (T.weight c))) (c : Fin (T.classCount + q)) :
    Tendsto (fun j => pushWeight (T.roundedJoinLabel q w b (l j))
      (uniformFinWeight (roundedJoinOrder q w b (n j))) c) atTop
      (nhds ((T.join q b w hb hw hmass).weight c)) := by
  have he : ∀ᶠ j in atTop, pushWeight (T.roundedJoinLabel q w b (l j))
      (uniformFinWeight (roundedJoinOrder q w b (n j))) c =
      (Sum.elim
        (fun d => ((n j : ℝ) / roundedJoinOrder q w b (n j)) *
          pushWeight (l j) (uniformFinWeight (n j)) d)
        (fun _ : Fin q => (roundedRootSize w b (n j) : ℝ) / roundedJoinOrder q w b (n j)))
          (finSumFinEquiv.symm c) := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    exact congrFun (T.pushWeight_roundedJoinLabel q w b (l j) (by omega)) c
  have heq : (fun j => pushWeight (T.roundedJoinLabel q w b (l j))
      (uniformFinWeight (roundedJoinOrder q w b (n j))) c) =ᶠ[atTop]
      (fun j => Sum.elim
        (fun d => ((n j : ℝ) / roundedJoinOrder q w b (n j)) *
          pushWeight (l j) (uniformFinWeight (n j)) d)
        (fun _ : Fin q => (roundedRootSize w b (n j) : ℝ) / roundedJoinOrder q w b (n j))
          (finSumFinEquiv.symm c)) := he
  apply (tendsto_congr' heq).mpr
  change Tendsto _ atTop (nhds (Sum.elim (fun d => b * T.weight d) (fun _ => w)
    (finSumFinEquiv.symm c)))
  cases finSumFinEquiv.symm c with
  | inl d => exact (tendsto_data_div_roundedJoinOrder q hw.le hb hmass hn).mul (hl d)
  | inr r => exact tendsto_root_div_roundedJoinOrder q hw.le hb hmass hn

/-- Choosing the canonical rounded realization after joining, or joining
the canonical data realization first, costs only a vanishing edit distance. -/
theorem tendsto_editDistance_roundedJoin_realization
    (T : FiniteWeightedTemplate k) (hk : 0 < k) (q : ℕ)
    {w b : ℝ} (hw : 0 < w) (hb : 0 < b) (hmass : b + q * w = 1)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => editDistance (roundedJoin q w b (T.realization (n j)))
      ((T.join q b w hb hw hmass).realization (roundedJoinOrder q w b (n j))))
      atTop (nhds 0) := by
  have hN := tendsto_roundedJoinOrder q w b hn
  have h := (T.join q b w hb hw hmass).tendsto_editDistance_realize_of_proportions hk hN
    (fun j => T.roundedJoinLabel q w b (T.canonicalLabel (n j)))
    (fun j => (T.join q b w hb hw hmass).canonicalLabel (roundedJoinOrder q w b (n j)))
    (T.tendsto_roundedJoinLabel_proportions q hw hb hmass hn
      (fun j => T.canonicalLabel (n j))
      (fun c => (T.tendsto_canonicalLabel_proportions c).comp hn))
    (fun c => ((T.join q b w hb hw hmass).tendsto_canonicalLabel_proportions c).comp hN)
  apply h.congr'
  exact Eventually.of_forall fun j => congrArg (fun G => editDistance G
    ((T.join q b w hb hw hmass).realization (roundedJoinOrder q w b (n j))))
      (T.roundedJoin_realize (T.canonicalLabel (n j)) q b w hb hw hmass).symm

end SingletonTransfer.Structure.FiniteWeightedTemplate
