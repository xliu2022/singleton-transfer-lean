module

public import SingletonTransfer.Regularity.UnaryRepresentativeWeights
public import SingletonTransfer.Regularity.PrescribedLabels
public import SingletonTransfer.Palette.CoordinateDegreeRationalApproximation

/-! Every finite probability law is the limit of actual nonempty partition masses. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity

open Finset Filter Palette
open scoped BigOperators Topology

theorem exists_unary_weight_approximation {m : ℕ} (w : Fin m → ℝ)
    (hw : Palette.IsProbabilityWeight w) (N₀ : ℕ) :
    ∃ n : ℕ → ℕ, ∃ labels : ∀ j, Fin (n j) → Fin m,
      (∀ j, N₀ ≤ n j ∧ 0 < n j) ∧
      ∀ a : Fin m, Tendsto
        (fun j => (UnaryPartition.mk m (labels j)).labelMass a) atTop (𝓝 (w a)) := by
  classical
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_floorColorCounts_pos hw)
  let c : ℕ → Fin m → ℕ := fun j a => (N₀+1)*floorColorCounts w (j+M) a
  let n : ℕ → ℕ := fun j => ∑ a, c j a
  have hn (j : ℕ) : n j = (N₀+1)*(∑ a, floorColorCounts w (j+M) a) := by
    simp only [n, c, Finset.mul_sum]
  have hsum (j : ℕ) : 0 < ∑ a, floorColorCounts w (j+M) a :=
    hM (j+M) (Nat.le_add_left M j)
  have hsize (j : ℕ) : N₀ ≤ n j ∧ 0 < n j := by
    rw [hn]
    exact ⟨(Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (hsum j)),
      Nat.mul_pos (Nat.succ_pos _) (hsum j)⟩
  have hlabels (j : ℕ) : ∃ f : Fin (n j) → Fin m,
      ∀ a, (labelCell f a).card = c j a :=
    exists_label_card (c j) (by rw [Fintype.card_fin])
  choose labels hlabels using hlabels
  have hmass (j : ℕ) (a : Fin m) :
      (UnaryPartition.mk m (labels j)).labelMass a = normalizedFloorWeight w (j+M) a := by
    rw [UnaryPartition.labelMass_eq]
    change ((labelCell (labels j) a).card : ℝ)/(Fintype.card (Fin (n j))) = _
    rw [hlabels j a, Fintype.card_fin, hn]
    dsimp only [c, normalizedFloorWeight]
    rw [Nat.cast_mul, Nat.cast_mul]
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N₀))
  have hshift : Tendsto (fun j : ℕ => j+M) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    exact hj.trans (Nat.le_add_right _ _)
  have hlim := (tendsto_normalizedFloorWeight hw).comp hshift
  refine ⟨n,labels,hsize,?_⟩
  intro a
  simpa only [hmass, Function.comp_apply] using (tendsto_pi_nhds.mp hlim a)

end SingletonTransfer.Regularity
