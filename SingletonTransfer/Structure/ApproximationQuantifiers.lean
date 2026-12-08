module

public import SingletonTransfer.Structure.NearExtremal
public import SingletonTransfer.Density.OrdinaryExtremal
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sequential and epsilon--delta formulations for actual finite graphs

The reverse implication constructs genuine counterexample graphs of order at
least `j+1` and deficit at most `1/(j+1)`.  Their densities converge to the
actual Turan density using the finite extremal-number upper bound.  No limit
representation or compactness hypothesis is needed for this logical step.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}

def SequentialApproximation (F : ∀ i, KGraph k (C i))
    (P : ℝ → (n : ℕ) → KGraph k (Fin n) → Prop) : Prop :=
  ∀ (N : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (N j))), NearExtremal F N G →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, P ε (N j) (G j)

def UniformApproximation (F : ∀ i, KGraph k (C i))
    (P : ℝ → (n : ℕ) → KGraph k (Fin n) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ,
    ∀ n : ℕ, n₀ ≤ n → ∀ G : KGraph k (Fin n), FreeFamily F G →
      OrdinaryDensity.density F - δ ≤ G.uniformValue → P ε n G

theorem UniformApproximation.sequential {F : ∀ i, KGraph k (C i)}
    {P : ℝ → (n : ℕ) → KGraph k (Fin n) → Prop} (h : UniformApproximation F P) :
    SequentialApproximation F P := by
  intro N G hG ε hε
  obtain ⟨δ, hδ, n₀, hn₀⟩ := h ε hε
  have hp := hG.2.2.eventually (lt_mem_nhds (sub_lt_self (OrdinaryDensity.density F) hδ))
  filter_upwards [hG.1.eventually (eventually_ge_atTop n₀), hp] with j hj hpj
  exact hn₀ (N j) hj (G j) (hG.2.1 j) hpj.le

theorem SequentialApproximation.uniform {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty)
    {P : ℝ → (n : ℕ) → KGraph k (Fin n) → Prop} (h : SequentialApproximation F P) :
    UniformApproximation F P := by
  intro ε hε
  by_contra hn
  push Not at hn
  have hex (j : ℕ) : ∃ n : ℕ, ∃ G : KGraph k (Fin n),
      k + j + 1 ≤ n ∧ FreeFamily F G ∧
      OrdinaryDensity.density F - 1 / ((j + 1 : ℕ) : ℝ) ≤ G.uniformValue ∧ ¬P ε n G := by
    obtain ⟨n, hlarge, G, hfree, hd, hbad⟩ :=
      hn (1 / ((j + 1 : ℕ) : ℝ)) (by positivity) (k + j + 1)
    exact ⟨n, G, hlarge, hfree, hd, hbad⟩
  choose N G hlarge hfree hlower hbad using hex
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with j hj
    have hnj := hlarge j
    omega
  have hsmall : Tendsto (fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ)) atTop (nhds (0 : ℝ)) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlo : Tendsto (fun j => OrdinaryDensity.density F - 1 / ((j + 1 : ℕ) : ℝ))
      atTop (nhds (OrdinaryDensity.density F)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hsmall
  have hhi := (OrdinaryDensity.tendsto_finiteDensity hF).comp hN
  have hp : Tendsto (fun j => (G j).uniformValue) atTop (nhds (OrdinaryDensity.density F)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi hlower
    intro j
    have hnj := hlarge j
    have hnpos : 0 < Fintype.card (Fin (N j)) := by simp only [Fintype.card_fin]; omega
    have hnk : k ≤ Fintype.card (Fin (N j)) := by simp only [Fintype.card_fin]; omega
    exact ((G j).uniformValue_le_edgeDensity hnpos hnk).trans
      (OrdinaryDensity.edgeDensity_le_finiteDensity (G j) (hfree j))
  have hevent := h N G ⟨hN, hfree, hp⟩ ε hε
  obtain ⟨j, hj⟩ := hevent.exists
  exact hbad j hj

/-- The two standard formulations are equivalent for any actual finite-graph output property. -/
theorem sequentialApproximation_iff_uniform (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (P : ℝ → (n : ℕ) → KGraph k (Fin n) → Prop) :
    SequentialApproximation F P ↔ UniformApproximation F P :=
  ⟨SequentialApproximation.uniform hF, UniformApproximation.sequential⟩

end SingletonTransfer.KGraph
