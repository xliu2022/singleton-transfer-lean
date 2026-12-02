module

public import SingletonTransfer.Cherry.ObservationLaws
public import SingletonTransfer.Cherry.ReservoirGaps

/-!
# Quantitative laws supplied by actual ordered reservoirs

The actual target joint law is close to the independent block-sampling
mixture. Every reference profile mixture is close to any fixed three-gap
reference law. Two blocks in the same pair gap have the asserted expected
empirical-law distance.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open WeightedKernel
open OrderedReservoir

universe u v
attribute [local instance] Classical.propDecidable

namespace EvaluationModel

variable {Q D h r B : ℕ} {X : Type u} [Fintype X]

def targetPair (p : Face 2 (Fin h)) : Face 2 (Fin (order h B)) :=
  Face.map (target h B).toEmbedding p

def incidenceBlock (M : EvaluationModel Q (Fin (order h B)) X)
    (p : Face 2 (Fin h)) (i : Fin h) : Fin B → X → Fin Q :=
  fun u => M.evaluation (targetPair p) (block B i.castSucc u)

def referenceBlock (M : EvaluationModel Q (Fin (order h B)) X)
    (p : Face 2 (Fin h)) (g : Fin 3) : Fin B → X → Fin Q :=
  fun u => M.evaluation (targetPair p) (block B (referenceGap p g) u)

def referenceProfileLaw (M : EvaluationModel Q (Fin (order h B)) X)
    (p : Face 2 (Fin h)) : (Fin 3 → Fin Q) → ℝ :=
  blockJointLaw (M.weight (targetPair p)) (M.referenceBlock p)

theorem probability_referenceProfileLaw (M : EvaluationModel Q (Fin (order h B)) X)
    (p : Face 2 (Fin h)) (hB : 0 < B) :
    Palette.IsProbabilityWeight (M.referenceProfileLaw p) :=
  isProbabilityWeight_blockJointLaw (M.probability _) hB _

theorem Homogeneous.referenceProfileLaw_distance
    {M : EvaluationModel Q (Fin (order h B)) X} {η : ℝ}
    (hM : M.Homogeneous D η) (hD : 3 ≤ D) (hB : 0 < B)
    (p : Face 2 (Fin h)) (p₀ : Face 2 (Fin (order h B)))
    (v₀ : Fin 3 → Fin (order h B)) (hv₀ : ∀ g, p₀.InGap g (v₀ g)) :
    lawDistance (M.referenceProfileLaw p) (M.threeGapLaw p₀ v₀) ≤ η := by
  apply lawDistance_blockJointLaw_le _ hB
  intro u
  exact (hM.threeGapLaw_distance hD (targetPair p) p₀
    (fun g => block B (referenceGap p g) (u g)) v₀
    (fun g => reference_block_inGap p g (u g)) hv₀).le

theorem observationLaw_replacement (M : EvaluationModel Q (Fin (order (r+2) B)) X)
    (p : Face 2 (Fin (r+2))) (u : Fin (r+2) → Fin B) :
    M.observationLaw p (replacement p.val u) =
      Palette.pushWeight (fun x j => M.incidenceBlock p (ObservationShape.external p j)
        (u (ObservationShape.external p j)) x) (M.weight (targetPair p)) := by
  simp only [observationLaw]
  rw [pair_replacement p u]
  simp only [replacement_external p u, incidenceBlock, targetPair]

theorem Homogeneous.incidenceBlockJointLaw_distance
    {M : EvaluationModel Q (Fin (order (r+2) B)) X} {η : ℝ}
    (hM : M.Homogeneous D η) (hr : r ≤ D) (hB : 0 < B)
    (p : Face 2 (Fin (r+2))) :
    lawDistance
      (blockJointLaw (M.weight (targetPair p))
        (fun j => M.incidenceBlock p (ObservationShape.external p j)))
      (M.observationLaw p (target (r+2) B)) ≤ η := by
  apply lawDistance_blockJointLaw_le _ hB
  intro u
  let u' : Fin (r+2) → Fin B := Function.extend (ObservationShape.external p) u
    (fun _ => ⟨0,hB⟩)
  have he : M.observationLaw p (replacement p.val u') =
      sampledObservationLaw (M.weight (targetPair p))
        (fun j => M.incidenceBlock p (ObservationShape.external p j)) u := by
    rw [M.observationLaw_replacement p u']
    unfold sampledObservationLaw
    congr 1
    funext x j
    change M.incidenceBlock p (ObservationShape.external p j)
      (Function.extend (ObservationShape.external p) u (fun _ => ⟨0,hB⟩)
        (ObservationShape.external p j)) x = _
    rw [(ObservationShape.external p).injective.extend_apply]
  rw [← he]
  exact (hM.2 r hr p _ _).le

end EvaluationModel

namespace EvaluationModel

variable {Q D B : ℕ} {I : Type v} {X : Type u} [LinearOrder I] [Fintype X]

theorem Homogeneous.block_law_distance
    {M : EvaluationModel Q I X} {η : ℝ}
    (hM : M.Homogeneous D η) (hD : 2 ≤ D) (hη : 0 ≤ η) (hB : 2 ≤ B)
    (p : Face 2 I) (g : Fin 3) (f f' : Fin B ↪o I)
    (hf : ∀ i, p.InGap g (f i)) (hf' : ∀ i, p.InGap g (f' i))
    (hdisjoint : ∀ i j, f i ≠ f' j) :
    mean (M.weight p) (fun x => lawDistance
      (blockLaw (fun i => M.evaluation p (f i)) x)
      (blockLaw (fun i => M.evaluation p (f' i)) x)) ≤
      (Q : ℝ) * Real.sqrt (2 / (B : ℝ) + 4 * η) := by
  let i₀ : Fin B := ⟨0, by omega⟩
  let i₁ : Fin B := ⟨1, by omega⟩
  have h01 : f' i₀ ≠ f' i₁ := f'.injective.ne (by intro h; have := congrArg Fin.val h; simp [i₀,i₁] at this)
  have hbound (a : Fin Q) (v w : I) (hv : p.InGap g v) (hw : p.InGap g w) (hne : v ≠ w) :
      |M.diagonalMoment p v w a - M.diagonalMoment p (f' i₀) (f' i₁) a| ≤ η :=
    (hM.diagonalMoment_distance hD p p g v w (f' i₀) (f' i₁)
      hv hw hne (hf' i₀) (hf' i₁) h01 a).le
  apply (mean_lawDistance_blockLaw_le (M.probability p) (by omega)
    (fun i => M.evaluation p (f i)) (fun i => M.evaluation p (f' i))
    (b := fun a => M.diagonalMoment p (f' i₀) (f' i₁) a)
    (fun a => add_nonneg (M.diagonalMoment_nonneg _ _ _ _) hη) ?_ ?_ ?_).trans_eq
      (by simp only [Fintype.card_fin])
  · intro a i j hij
    have hb := hbound a (f i) (f j) (hf i) (hf j) (f.injective.ne hij)
    change M.diagonalMoment p (f i) (f j) a ≤ _
    linarith only [(abs_le.mp hb).2]
  · intro a i j hij
    have hb := hbound a (f' i) (f' j) (hf' i) (hf' j) (f'.injective.ne hij)
    change M.diagonalMoment p (f' i) (f' j) a ≤ _
    linarith only [(abs_le.mp hb).2]
  · intro a i j
    have hb := hbound a (f i) (f' j) (hf i) (hf' j) (hdisjoint i j)
    change _ ≤ M.diagonalMoment p (f i) (f' j) a
    linarith only [(abs_le.mp hb).1]

end EvaluationModel
end SingletonTransfer.Cherry
