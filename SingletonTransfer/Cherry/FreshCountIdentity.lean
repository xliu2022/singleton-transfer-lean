module

public import SingletonTransfer.Cherry.ObservationCounts
public import SingletonTransfer.Hypergraph.FacePaletteCounts
public import SingletonTransfer.Palette.ProfileMarginals

/-!
# Exact fresh-count and reused-profile experiments for a source graph

Different edge incidences are different observation coordinates. Their
conditional product law therefore factors over the actual graph edges.
The reference-profile experiment keeps one letter per pair and gap, and
finite Jensen supplies the power loss in the observation argument.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.ProfileExperiment

open WeightedKernel
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {r Q : ℕ} {X : Type u} [Fintype X]

abbrev Pair := Face 2 (Fin (r+2))

def profileWeights (ν : Pair (r := r) → X → Fin 3 → Fin Q → ℝ)
    (x : Pair (r := r) → X) : Pair (r := r) → (Fin 3 → Fin Q) → ℝ :=
  fun p => piWeight (ν p (x p))

def freshWeights (ν : Pair (r := r) → X → Fin 3 → Fin Q → ℝ)
    (x : Pair (r := r) → X) : Pair (r := r) → (Fin r → Fin Q) → ℝ :=
  fun p => piWeight (fun j => ν p (x p)
    (OrderedReservoir.sourceGap p (ObservationShape.external p j)))

def profileMixture (μ : Pair (r := r) → X → ℝ)
    (ν : Pair (r := r) → X → Fin 3 → Fin Q → ℝ) :
    Pair (r := r) → (Fin 3 → Fin Q) → ℝ :=
  fun p => mixtureLaw (μ p) (fun x => piWeight (ν p x))

def freshMixture (μ : Pair (r := r) → X → ℝ)
    (ν : Pair (r := r) → X → Fin 3 → Fin Q → ℝ) :
    Pair (r := r) → (Fin r → Fin Q) → ℝ :=
  fun p => mixtureLaw (μ p) (fun x => piWeight (fun j => ν p x
    (OrderedReservoir.sourceGap p (ObservationShape.external p j))))

omit [Fintype X] in
theorem conditional_freshCount_identity (H : KGraph 3 (Fin (r+2))) (R : Palette 3 (Fin Q))
    {ν : Pair (r := r) → X → Fin 3 → Fin Q → ℝ}
    (hν : ∀ p x g, Palette.IsProbabilityWeight (ν p x g)) (x : Pair (r := r) → X) :
    lawCount H (fun _ => R.tuples) (freshWeights ν x) =
      freshObservationCount H.edgeFacePositions (fun _ => indicator R.profilePalette.tuples)
        (profileWeights ν x) := by
  classical
  let ω : Pair (r := r) × Fin r → Fin Q → ℝ := fun pj =>
    ν pj.1 (x pj.1) (OrderedReservoir.sourceGap pj.1 (ObservationShape.external pj.1 pj.2))
  calc
    _ = mean (piWeight ω) (fun z =>
        ∏ e : H.edges, indicator R.tuples (fun i => z (edgeCoordinates H (e,i)))) := by
      exact mean_nested_pi_laws
        (fun p j => ν p (x p) (OrderedReservoir.sourceGap p (ObservationShape.external p j)))
        (fun z => ∏ e : H.edges, indicator R.tuples (fun i => z (edgeCoordinates H (e,i))))
    _ = ∏ e : H.edges, mean (piWeight (fun i => ω (edgeCoordinates H (e,i))))
        (indicator R.tuples) :=
      mean_disjoint_blocks ω (fun pj => hν _ _ _) (edgeCoordinates H) (fun _ => indicator R.tuples)
    _ = _ := by
      unfold freshObservationCount
      apply Finset.prod_congr rfl
      intro e _
      have hw : (fun i => ω (edgeCoordinates H (e,i))) =
          (fun i => ν (H.edgeFacePositions e i) (x (H.edgeFacePositions e i)) i) := by
        funext i
        dsimp only [ω]
        rw [show edgeCoordinates H (e,i) = edgeIncidence (edgeFace H e) i from rfl]
        rw [edgeIncidence_sourceGap (edgeFace H e) i]
        rfl
      rw [hw]
      exact (Palette.mean_profilePalette_indicator R
        (fun i j => hν (H.edgeFacePositions e i) (x (H.edgeFacePositions e i)) j)).symm

theorem lawCount_freshMixture (H : KGraph 3 (Fin (r+2))) (R : Palette 3 (Fin Q))
    (μ : Pair (r := r) → X → ℝ)
    {ν : Pair (r := r) → X → Fin 3 → Fin Q → ℝ}
    (hν : ∀ p x g, Palette.IsProbabilityWeight (ν p x g)) :
    lawCount H (fun _ => R.tuples) (freshMixture μ ν) =
      mean (piWeight μ) (fun x =>
        freshObservationCount H.edgeFacePositions (fun _ => indicator R.profilePalette.tuples)
          (profileWeights ν x)) := by
  classical
  unfold lawCount freshMixture
  rw [← mixtureLaw_pi μ
    (fun p x => piWeight (fun j => ν p x
      (OrderedReservoir.sourceGap p (ObservationShape.external p j))))]
  rw [mean_mixtureLaw]
  apply congrArg (mean (piWeight μ))
  funext x
  exact conditional_freshCount_identity H R hν x

theorem reusedCount_profileMixture (H : KGraph 3 (Fin (r+2))) (R : Palette 3 (Fin Q))
    (μ : Pair (r := r) → X → ℝ) (ν : Pair (r := r) → X → Fin 3 → Fin Q → ℝ) :
    reusedObservationCount H.edgeFacePositions (fun _ => indicator R.profilePalette.tuples)
        (profileMixture μ ν) =
      mean (piWeight μ) (fun x =>
        reusedObservationCount H.edgeFacePositions (fun _ => indicator R.profilePalette.tuples)
          (profileWeights ν x)) := by
  classical
  unfold reusedObservationCount profileMixture
  rw [← mixtureLaw_pi μ (fun p x => piWeight (ν p x)), mean_mixtureLaw]
  rfl

theorem reusedCount_pow_le_lawCount_freshMixture
    (H : KGraph 3 (Fin (r+2))) (R : Palette 3 (Fin Q))
    {μ : Pair (r := r) → X → ℝ} (hμ : ∀ p, Palette.IsProbabilityWeight (μ p))
    {ν : Pair (r := r) → X → Fin 3 → Fin Q → ℝ}
    (hν : ∀ p x g, Palette.IsProbabilityWeight (ν p x g)) :
    (reusedObservationCount H.edgeFacePositions (fun _ => indicator R.profilePalette.tuples)
      (profileMixture μ ν)) ^ H.edges.card ≤ lawCount H (fun _ => R.tuples) (freshMixture μ ν) := by
  rw [lawCount_freshMixture H R μ hν, reusedCount_profileMixture H R μ ν]
  have hrel (_e : H.edges) (z : Fin 3 → Fin 3 → Fin Q) :
      indicator R.profilePalette.tuples z ∈ Set.Icc (0 : ℝ) 1 := by
    unfold indicator
    split_ifs <;> norm_num
  have h := mean_reusedObservationCount_pow_le_mean_fresh
    (ν := profileWeights ν) H.edgeFacePositions
    (isProbabilityWeight_pi hμ) (fun x p => isProbabilityWeight_pi (hν p (x p))) hrel
  simpa only [Fintype.card_coe] using h

end SingletonTransfer.Cherry.ProfileExperiment
