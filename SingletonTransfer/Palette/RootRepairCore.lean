module

public import SingletonTransfer.Palette.NormalizedCoordinateRestriction
public import SingletonTransfer.Palette.RootLabelLinkBounds
public import SingletonTransfer.Transforms.TernaryRepairStability

/-!
# An actual stable core after weighted root repair

The tolerance is fixed before the deficient capacity and every palette.
Deleting a small tuple mass gives an induced surviving color set, its
actual normalized weight, inherited valid labels, and all proved numerical
conditions for extending those labels in the original palette.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w
variable {q : ℕ} {V : Type u} [Fintype V] {ι : Type v} {W : ι → Type w}

attribute [local instance] Classical.propDecidable

structure RootRepairCore (A : ∀ i, Palette 3 (W i)) (q : ℕ)
    (Q : Palette 3 V) (μ : V → ℝ) (a κ ζ e : ℝ) where
  colors : Finset V
  retained_pos : 0 < mass μ colors
  relation : Palette 3 colors
  relation_subset : relation.tuples ⊆ (Q.induce colors).tuples
  labels : colors → Option (Fin q)
  valid : ValidRootLabelling A relation labels
  loss : ℝ
  loss_nonneg : 0 ≤ loss
  degree : relation.CoordinateDegreeAtLeast (normalizedRestriction μ colors) (phi q 3 a - loss)
  numeric : TernaryRootRepairConditions q κ ζ e a
    (rootBlockMass (normalizedRestriction μ colors) labels) (mass μ colorsᶜ) loss

def RootRepairCore.into {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V}
    {μ : V → ℝ} {a κ ζ e : ℝ} (C : RootRepairCore A q Q μ a κ ζ e) :
    Hom C.relation Q := (Q.induceHom C.colors).comp (homOfSubset C.relation_subset)

@[simp] theorem RootRepairCore.into_apply {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V}
    {μ : V → ℝ} {a κ ζ e : ℝ} (C : RootRepairCore A q Q μ a κ ζ e) (x : C.colors) :
    C.into x = x.val := rfl

/-- No value of the original density is used in choosing the repair
allowance. Every field of the resulting core concerns actual relations. -/
theorem exists_root_repair_core_tolerance (q : ℕ) (hq : 5 ≤ q)
    {κ ζ e : ℝ} (hκ : 0 < κ) (hζ : 0 < ζ) (he : 0 < e) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (A : ∀ i, Palette 3 (W i)) (a : ℝ),
      a ∈ Set.Icc (0 : ℝ) (1 - κ) → deficientCoordinateCapacity A ≤ a →
      ∀ (Q Q₀ : Palette 3 V) (μ : V → ℝ), IsProbabilityWeight μ →
      Q.CoordinateDegreeAtLeast μ (phi q 3 a) → Q₀.tuples ⊆ Q.tuples →
      ∀ ρ : V → Option (Fin q), ValidRootLabelling A Q₀ ρ →
        mass (piWeight (fun _ : Fin 3 => μ)) (Q.tuples \ Q₀.tuples) ≤ θ →
        Nonempty (RootRepairCore A q Q μ a κ ζ e) := by
  obtain ⟨δ, hδ, hδhalf, hstable⟩ := exists_uniform_ternary_repair_stability q hq hκ hζ he
  let τ : ℝ := δ / 26
  let θ : ℝ := τ ^ 2
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hratio : θ / τ = τ := by dsimp only [θ]; field_simp
  have hsmall : 3 * θ / τ < 1 := by
    rw [mul_div_assoc, hratio]
    dsimp only [τ]
    linarith only [hδhalf]
  refine ⟨θ, hθ, ?_⟩
  intro A a ha hcap Q Q₀ μ hμ hdeg hsub ρ hvalid hcost
  obtain ⟨C, hCpos, hCbad, hCdeg⟩ := exists_normalized_coordinate_core Q Q₀ hsub hμ
    hdeg hτ hcost hsmall
  let ν := normalizedRestriction μ C
  let R := Q₀.induce C
  let ℓ : C → Option (Fin q) := fun x => ρ x.val
  let ε : ℝ := 13 * τ
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hprob : IsProbabilityWeight ν := isProbabilityWeight_normalizedRestriction hμ.1 C hCpos
  have hlabel : ValidRootLabelling A R ℓ := hvalid.induce C
  have hdegree : R.CoordinateDegreeAtLeast ν (phi q 3 a - ε) := by
    have heq : phi q 3 a - τ - 12 * θ / τ = phi q 3 a - ε := by
      rw [mul_div_assoc, hratio]
      dsimp only [ε]
      ring
    simpa only [heq] using hCdeg
  have hZ : mass μ Cᶜ ∈ Set.Icc (0 : ℝ) δ := by
    refine ⟨mass_nonneg hμ.1 _, ?_⟩
    rw [mul_div_assoc, hratio] at hCbad
    have ht : 3 * τ ≤ δ := by dsimp only [τ]; linarith only [hδ]
    exact hCbad.trans ht
  have hE : ε ∈ Set.Icc (0 : ℝ) δ := by
    refine ⟨hε, ?_⟩
    dsimp only [ε, τ]
    linarith only [hδ]
  have hmass := hlabel.mass_bounds hq hprob hdegree hcap
  have ha1 : a ≤ 1 := by linarith only [ha.2, hκ]
  obtain ⟨s, hs, hcross, _, _, _⟩ := exists_ternary_degree_crossing q hq ha1
  have hnumeric := hstable a s ha hs hcross (rootBlockMass ν ℓ)
    (rootBlockMass_nonneg hprob.1 ℓ) (sum_rootBlockMass_mem_Icc hprob ℓ).2
    (mass μ Cᶜ) ε hZ hE hmass.1 hmass.2
  refine ⟨{
    colors := C
    retained_pos := hCpos
    relation := R
    relation_subset := ?_
    labels := ℓ
    valid := hlabel
    loss := ε
    loss_nonneg := hε
    degree := hdegree
    numeric := hnumeric }⟩
  intro t ht
  exact mem_induce.mpr (hsub (mem_induce.mp ht))

end SingletonTransfer.Palette
