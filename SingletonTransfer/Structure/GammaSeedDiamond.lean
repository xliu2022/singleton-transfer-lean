module

public import SingletonTransfer.Structure.GammaSeed
public import SingletonTransfer.Palette.CopyCounts
public import SingletonTransfer.Palette.HomDensityWeights

/-!
# A fixed finite homomorphism coordinate separating the Gamma templates

The source is the genuine diamond `123,124`. Its weighted homomorphism
density is computed from all maps of its four vertices, including maps
identifying the two nonadjacent tips. The result strictly separates the
positive optimal template parameters in `(0,1/6)`.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.GammaSeed

open KGraph Palette WeightedKernel
open scoped BigOperators

/-- The actual two-edge diamond, with the nonadjacent tips allowed to
coincide under homomorphisms. -/
def diamond : KGraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {0, 1, 3}}
  uniform := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide

def diamondTest : FiniteGraph 3 := ⟨4, diamond⟩

theorem mem_homFunctions_diamond (f : Fin 4 → Fin 6) :
    f ∈ homFunctions diamond.toPalette graph.toPalette ↔
      {f 0, f 1, f 2} ∈ graph.edges ∧ {f 0, f 1, f 3} ∈ graph.edges := by
  constructor
  · intro hf
    let h : Hom diamond graph := Hom.ofPalette ⟨f, mem_homFunctions.mp hf⟩
    exact ⟨by simpa only [h, KGraph.Hom.ofPalette, Finset.image_insert, Finset.image_singleton] using
      h.map_edge {0, 1, 2} (by decide),
      by simpa only [h, KGraph.Hom.ofPalette, Finset.image_insert, Finset.image_singleton] using
      h.map_edge {0, 1, 3} (by decide)⟩
  · intro hf
    let h : Hom diamond graph :=
      { toFun := f
        map_edge := by
          intro e he
          simp only [diamond, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · simpa only [Finset.image_insert, Finset.image_singleton] using hf.1
          · simpa only [Finset.image_insert, Finset.image_singleton] using hf.2 }
    exact mem_homFunctions.mpr h.toPalette.map_tuple

private theorem sum_fun_fin_succ {n : ℕ} (g : (Fin (n + 1) → Fin 6) → ℝ) :
    (∑ t, g t) = ∑ x : Fin 6, ∑ t : Fin n → Fin 6, g (Fin.cons x t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 6)).sum_comp g,
    Fintype.sum_prod_type]
  rfl

private theorem sum_fun_fin_four (g : (Fin 4 → Fin 6) → ℝ) :
    (∑ t, g t) = ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, ∑ d : Fin 6,
      g ![a, b, c, d] := by
  simp only [sum_fun_fin_succ, Fintype.sum_unique]
  rfl

/-- The actual all-map polynomial, before inserting any special weights. -/
theorem homDensity_diamond_sum (x : Fin 6 → ℝ) :
    homDensity diamond.toPalette graph.toPalette x =
      ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, ∑ d : Fin 6,
        if {a, b, c} ∈ graph.edges ∧ {a, b, d} ∈ graph.edges
          then x a * x b * x c * x d else 0 := by
  classical
  have hh : homFunctions diamond.toPalette graph.toPalette =
      Finset.univ.filter (fun f : Fin 4 → Fin 6 =>
        {f 0, f 1, f 2} ∈ graph.edges ∧ {f 0, f 1, f 3} ∈ graph.edges) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_homFunctions_diamond]
  rw [homDensity, mass, hh, Finset.sum_filter, sum_fun_fin_four]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  simp [piWeight, Fin.prod_univ_succ, mul_assoc]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Exact diamond moment of the actual positive optimizing family. -/
theorem homDensity_diamond_weight (u : ℝ) :
    homDensity diamond.toPalette graph.toPalette (weight u) =
      2 * (3 * u ^ 2 - u + 1) / 27 := by
  rw [homDensity_diamond_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp (disch := decide) only [ite_eq_left, ite_eq_right, add_zero, zero_add]
  dsimp [weight]
  ring

/-- The separating polynomial is an actual finite template profile
coordinate, not an auxiliary quantity assigned to the parameter. -/
theorem template_profile_diamond (u : ℝ) (hu : 0 < u) (hu' : u < 1 / 6) :
    ((template u hu hu').profile diamondTest : ℝ) =
      2 * (3 * u ^ 2 - u + 1) / 27 :=
  homDensity_diamond_weight u

end SingletonTransfer.Structure.GammaSeed
