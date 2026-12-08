module

public import SingletonTransfer.Structure.ProfileKernelRepresentation
public import SingletonTransfer.Structure.StabilityTransferAssumingRepresentation

/-!
# Unconditional finite canonical recovery and ordinary stability transfer

Every finite hom-density limit now has a proved actual hypergraphon
representation. Consequently the finite recovery, uniform approximation,
and comparison-family arguments apply to arbitrary near-extremal target
sequences. No supplied kernel limit or representation inclusion is needed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon MeasureTheory Filter
open scoped Topology

universe u v
variable {r q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Every near-extremal target sequence has actual finite canonical
approximations, with the prescribed data and root proportions. -/
theorem finiteCanonicalApproximation_sequential
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (r + 3) C ≤ q) :
    let M := optimalJoinMasses F hF (by omega) q hq
    SequentialApproximation (fun _ : Unit => forbiddenGraph F hF (by omega) q hq)
      (fun ε _ G => FiniteCanonicalApproximation F (forbiddenGraph F hF (by omega) q hq)
        q (OrdinaryDensity.density F) M.dataMass M.rootMass ε G) :=
  finiteCanonicalApproximation_sequential_assuming_representation
    (limitProfiles_subset_kernelProfiles (by omega)) F hF q hq

/-- The actual partition, hom-free data graph and vanishing finite edit
error hold eventually along every actual near-extremal sequence. -/
theorem eventually_finiteCanonicalApproximation
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (r + 3) C ≤ q)
    {N : ℕ → ℕ} (G : ∀ j, KGraph (r + 3) (Fin (N j)))
    (hG : NearExtremal (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) N G) :
    let M := optimalJoinMasses F hF (by omega) q hq
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      FiniteCanonicalApproximation F (forbiddenGraph F hF (by omega) q hq)
        q (OrdinaryDensity.density F) M.dataMass M.rootMass ε (G j) :=
  finiteCanonicalApproximation_sequential F hF q hq N G hG

/-- Uniform epsilon-delta form of the finite canonical approximation,
with actual finite output and unordered-edge discrepancy bounds. -/
theorem finiteCanonicalApproximation_uniform
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (r + 3) C ≤ q) :
    let M := optimalJoinMasses F hF (by omega) q hq
    UniformApproximation (fun _ : Unit => forbiddenGraph F hF (by omega) q hq)
      (fun ε _ G => FiniteCanonicalApproximation F (forbiddenGraph F hF (by omega) q hq)
        q (OrdinaryDensity.density F) M.dataMass M.rootMass ε G) :=
  finiteCanonicalApproximation_uniform_assuming_representation
    (limitProfiles_subset_kernelProfiles (by omega)) F hF q hq

/-- Any ordinary stability comparison family for the source gives one
for the single forbidden graph, chosen separately at each order. -/
theorem stableWith_forbiddenGraph
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (r + 3) C ≤ q) {t : ℕ}
    (hstable : StableWith F t) :
    StableWith (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) t :=
  stableWith_forbiddenGraph_assuming_representation
    (limitProfiles_subset_kernelProfiles (by omega)) F hF q hq hstable

/-- Ordinary stability with each finite comparison-list size transfers
in both directions, with no kernel or representation premise. -/
theorem stableWith_forbiddenGraph_iff
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (r + 3) C ≤ q) (t : ℕ) :
    StableWith F t ↔ StableWith (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) t :=
  stableWith_iff_assuming_representation
    (limitProfiles_subset_kernelProfiles (by omega)) F hF q hq t

/-- Equality of the actual ordinary stability numbers, including infinity. -/
theorem stabilityNumber_eq_forbiddenGraph
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (r + 3) C ≤ q) :
    stabilityNumber F =
      stabilityNumber (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) :=
  stabilityNumber_eq_assuming_representation
    (limitProfiles_subset_kernelProfiles (by omega)) F hF q hq

end SingletonTransfer.Structure
