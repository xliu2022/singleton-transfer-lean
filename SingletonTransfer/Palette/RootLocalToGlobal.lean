module

public import SingletonTransfer.Palette.RootRepairExtension
public import SingletonTransfer.Palette.UniformRootRepairCore
public import SingletonTransfer.Palette.WeightedRootRepair
public import SingletonTransfer.Constructions.BoundedRootPinning

/-!
# Unconditional local-to-global root labels above the vertex-pair threshold

The cutoff is fixed before the actual capacity, the host order, and its
positive real weights. Genuine weighted removal supplies the stable core;
actual finite pinning witnesses and anchor gluing then label the full
original palette. No repair, tester, regularity, or pinning hypothesis
remains in the conclusion.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v
variable {ι : Type u} {W : ι → Type v} [∀ i, Fintype (W i)]

attribute [local instance] Classical.propDecidable

theorem exists_root_local_to_global_degree_bound
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (q : ℕ) (hq : 5 ≤ q) {κ : ℝ} (hκ : 0 < κ) (hκone : κ ≤ 1)
    (H : ℕ) (hH3 : 3 ≤ H) (hH : ∀ i, Fintype.card (W i) ≤ H) :
    ∃ M : ℕ, 0 < M ∧ ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) (1 - κ) →
      deficientCoordinateCapacity A ≤ a → ∀ m : ℕ, ∀ μ : Fin m → ℝ,
      IsProbabilityWeight μ → (∀ x, 0 < μ x) → ∀ Q : Palette 3 (Fin m), Q.Rainbow →
      Q.CoordinateDegreeAtLeast μ (phi q 3 a) → LocallyRootLabelled A Q q M →
        ∃ ρ : Fin m → Option (Fin q), ValidRootLabelling A Q ρ := by
  obtain ⟨p, hp, ζ, hζ, hpin⟩ := exists_bounded_root_pinning A q hκ hκone
  let e : ℝ := 1 / (4 * ((q : ℝ) + 1))
  have he : 0 < e := by dsimp only [e]; positivity
  have hbudget : ((q : ℝ) + 1) * e < 1 := by
    have hqR : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have heq : ((q : ℝ) + 1) * e = 1 / 4 := by dsimp only [e]; field_simp
    rw [heq]
    norm_num
  obtain ⟨θ, hθ, hcore⟩ := exists_uniform_root_repair_core_tolerance q hq hκ hζ he
  obtain ⟨M₀, hM₀, hrepair⟩ := exists_weighted_rootLabelling_repair_bound A hA q H hH3 hH hθ
  let M := max M₀ (rootExtensionLocalBound q p H)
  refine ⟨M, hM₀.trans_le (le_max_left _ _), ?_⟩
  intro a ha hcap m μ hμ hpos Q hQ hdeg hlocal
  have hlocal₀ : LocallyRootLabelled A Q q M₀ :=
    fun S hS => hlocal S (hS.trans (le_max_left _ _))
  obtain ⟨Q₀, ρ, hsub, hvalid, hcost⟩ := hrepair m μ hμ Q hQ hlocal₀
  obtain ⟨C⟩ := hcore (Fin m) A a ha hcap Q Q₀ μ hμ hdeg hsub ρ hvalid (by
    convert hcost using 1
    congr 1
    ext t
    simp only [Finset.mem_sdiff])
  refine ⟨C.outsideLabels, C.valid_outsideLabels_of_bounded_pinning hA hH3 hH hQ hμ hpos hdeg
    he.le hbudget ?_ (le_max_right _ _) hlocal⟩
  intro x hbad
  obtain ⟨U, hUc, hx, hforce⟩ := hpin (rootDataColors C.labels) (Fin m)
    C.dataPalette Q C.dataInto x C.dataWeight a hcap ha.2
    (C.data_probability hμ) (C.data_degree hμ) hbad
  exact ⟨U, hUc, hx, rootForcedOn_of_induced hx hforce⟩

end SingletonTransfer.Palette
