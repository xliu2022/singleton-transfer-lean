module

public import SingletonTransfer.Palette.CoordinateDegreePushforward

/-! Symmetry turns stationarity into a separate minimum degree bound
in every coordinate, including all positive colors of an optimal weight. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open scoped BigOperators

universe u
variable {k : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

theorem Symmetric.conditionalDegree_eq {P : Palette k V} (hP : P.Symmetric)
    {w : V → ℝ} (hw : IsProbabilityWeight w) (s t : Fin k) (x : V) :
    conditionalDegree P w s x = conditionalDegree P w t x := by
  classical
  let σ := Equiv.swap s t
  let e : (Fin k → V) ≃ (Fin k → V) := Equiv.piCongrLeft' (fun _ => V) σ
  rw [conditionalDegree_eq_sample_update P hw,
    conditionalDegree_eq_sample_update P hw, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  have he : e z = z ∘ σ := by rfl
  rw [he]
  have hp : (∏ i, w ((z ∘ σ) i)) = ∏ i, w (z i) := Equiv.prod_comp σ (fun i => w (z i))
  rw [hp]
  have hu : Function.update (z ∘ σ) s x = Function.update z t x ∘ σ := by
    simpa only [σ, Equiv.symm_swap, Equiv.swap_apply_right] using
      (Function.update_comp_equiv z σ t x).symm
  rw [hu]
  simp only [hP.mem_comp_iff]

/-- Every positive color of an optimal symmetric weighting has each
conditional degree equal to the full tuple probability. -/
theorem Symmetric.conditionalDegree_eq_lagrangian {P : Palette k V}
    (hP : P.Symmetric) (hk : 0 < k) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hopt : weightedValue P w = lagrangian P)
    (s : Fin k) {x : V} (hx : 0 < w x) :
    conditionalDegree P w s x = lagrangian P := by
  have ht := totalDegree_eq_mul_lagrangian P hw hopt hx
  have he : totalDegree P w x = (k : ℝ) * conditionalDegree P w s x := by
    unfold totalDegree
    simp_rw [hP.conditionalDegree_eq hw _ s x]
    simp
  rw [he] at ht
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')) ht

theorem Symmetric.coordinateDegreeAtLeast_lagrangian {P : Palette k V}
    (hP : P.Symmetric) (hk : 0 < k) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hopt : weightedValue P w = lagrangian P) :
    P.CoordinateDegreeAtLeast w (lagrangian P) := by
  intro s x hx
  exact (hP.conditionalDegree_eq_lagrangian hk hw hopt s hx).ge

end SingletonTransfer.Palette
