module

public import SingletonTransfer.Cherry.ObservationRamsey
public import SingletonTransfer.Hypergraph.OrderedGapConfigurations
public import SingletonTransfer.Weighted.BlockMixtures
public import SingletonTransfer.Weighted.ProfileTrimming
public import SingletonTransfer.Palette.CountsUniformProjection

/-!
# Actual single-slot, diagonal two-slot, and three-gap laws

The ordered configuration identities identify every finite Ramsey color
with the required evaluation events. Diagonal two-slot events are invariant
under reversal, so the variance estimate needs no exchangeability premise.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.EvaluationModel

open WeightedKernel

universe u v
attribute [local instance] Classical.propDecidable
variable {Q D : ℕ} {I : Type u} {X : Type v} [LinearOrder I] [Fintype X]

def singleLaw (M : EvaluationModel Q I X) (p : Face 2 I) (v : I) : Fin Q → ℝ :=
  Palette.pushWeight (M.evaluation p v) (M.weight p)

def diagonalMoment (M : EvaluationModel Q I X) (p : Face 2 I) (v w : I) (a : Fin Q) : ℝ :=
  mean (M.weight p) (fun x => observationIndicator (M.evaluation p v) a x *
    observationIndicator (M.evaluation p w) a x)

theorem diagonalMoment_nonneg (M : EvaluationModel Q I X) (p : Face 2 I)
    (v w : I) (a : Fin Q) : 0 ≤ M.diagonalMoment p v w a :=
  mean_nonneg (M.probability p).1 (fun _ => mul_nonneg
    (observationIndicator_mem_Icc _ _ _).1 (observationIndicator_mem_Icc _ _ _).1)

theorem diagonalMoment_comm (M : EvaluationModel Q I X) (p : Face 2 I)
    (v w : I) (a : Fin Q) : M.diagonalMoment p v w a = M.diagonalMoment p w v a := by
  unfold diagonalMoment
  apply congrArg (mean (M.weight p))
  funext x
  exact mul_comm _ _

def threeGapLaw (M : EvaluationModel Q I X) (p : Face 2 I) (v : Fin 3 → I) :
    (Fin 3 → Fin Q) → ℝ := Palette.pushWeight (fun x g => M.evaluation p (v g) x) (M.weight p)

theorem probability_threeGapLaw (M : EvaluationModel Q I X) (p : Face 2 I) (v : Fin 3 → I) :
    Palette.IsProbabilityWeight (M.threeGapLaw p v) := (M.probability p).pushWeight _

theorem observationLaw_singleConfiguration (M : EvaluationModel Q I X)
    (p : Face 2 I) (g : Fin 3) (v : I) (hv : p.InGap g v) :
    M.observationLaw (Face.singleShape g) (p.singleConfiguration g v hv) =
      Palette.pushWeight (fun x (_ : Fin 1) => M.evaluation p v x) (M.weight p) := by
  simp only [observationLaw]
  rw [Face.singleConfiguration_pair p g v hv]
  simp only [Face.external_singleShape]
  rw [Face.singleConfiguration_at_free p g v hv]

theorem singleLaw_eq_observation_marginal (M : EvaluationModel Q I X)
    (p : Face 2 I) (g : Fin 3) (v : I) (hv : p.InGap g v) :
    M.singleLaw p v = Palette.pushWeight (fun z : Fin 1 → Fin Q => z 0)
      (M.observationLaw (Face.singleShape g) (p.singleConfiguration g v hv)) := by
  rw [observationLaw_singleConfiguration, ← Palette.pushWeight_comp]
  rfl

theorem Homogeneous.singleLaw_distance {M : EvaluationModel Q I X} {η : ℝ}
    (hM : M.Homogeneous D η) (hD : 1 ≤ D)
    (p p' : Face 2 I) (g : Fin 3) (v v' : I) (hv : p.InGap g v) (hv' : p'.InGap g v') :
    lawDistance (M.singleLaw p v) (M.singleLaw p' v') < η := by
  rw [M.singleLaw_eq_observation_marginal p g v hv,
    M.singleLaw_eq_observation_marginal p' g v' hv']
  exact (lawDistance_pushWeight_le _ _ _).trans_lt
    (hM.2 1 hD (Face.singleShape g) _ _)

theorem observationLaw_doubleConfiguration (M : EvaluationModel Q I X)
    (p : Face 2 I) (g : Fin 3) (v w : I)
    (hv : p.InGap g v) (hw : p.InGap g w) (hvw : v < w) :
    M.observationLaw (Face.doubleShape g) (p.doubleConfiguration g v w hv hw hvw) =
      Palette.pushWeight (fun x j => M.evaluation p (![v,w] j) x) (M.weight p) := by
  simp only [observationLaw]
  rw [Face.doubleConfiguration_pair p g v w hv hw hvw]
  simp only [Face.doubleConfiguration_external p g v w hv hw hvw]

theorem diagonalMoment_eq_observation_atom (M : EvaluationModel Q I X)
    (p : Face 2 I) (g : Fin 3) (v w : I)
    (hv : p.InGap g v) (hw : p.InGap g w) (hvw : v < w) (a : Fin Q) :
    M.diagonalMoment p v w a =
      M.observationLaw (Face.doubleShape g) (p.doubleConfiguration g v w hv hw hvw)
        (fun _ => a) := by
  rw [observationLaw_doubleConfiguration, pushWeight_apply_eq_mean]
  apply congrArg (mean (M.weight p))
  funext x
  have he : (fun j : Fin 2 => M.evaluation p (![v,w] j) x) = (fun _ => a) ↔
      M.evaluation p v x = a ∧ M.evaluation p w x = a := by
    simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [observationIndicator, he]
  by_cases h1 : M.evaluation p v x = a <;> by_cases h2 : M.evaluation p w x = a <;>
    simp only [h1, h2, ite_true, ite_false, true_and, false_and, mul_one, mul_zero]

theorem Homogeneous.diagonalMoment_distance_ordered {M : EvaluationModel Q I X} {η : ℝ}
    (hM : M.Homogeneous D η) (hD : 2 ≤ D)
    (p p' : Face 2 I) (g : Fin 3) (v w v' w' : I)
    (hv : p.InGap g v) (hw : p.InGap g w) (hvw : v < w)
    (hv' : p'.InGap g v') (hw' : p'.InGap g w') (hvw' : v' < w') (a : Fin Q) :
    |M.diagonalMoment p v w a - M.diagonalMoment p' v' w' a| < η := by
  rw [M.diagonalMoment_eq_observation_atom p g v w hv hw hvw a,
    M.diagonalMoment_eq_observation_atom p' g v' w' hv' hw' hvw' a]
  exact (abs_law_apply_sub_le_lawDistance _ _ _).trans_lt
    (hM.2 2 hD (Face.doubleShape g) _ _)

theorem Homogeneous.diagonalMoment_distance {M : EvaluationModel Q I X} {η : ℝ}
    (hM : M.Homogeneous D η) (hD : 2 ≤ D)
    (p p' : Face 2 I) (g : Fin 3) (v w v' w' : I)
    (hv : p.InGap g v) (hw : p.InGap g w) (hvw : v ≠ w)
    (hv' : p'.InGap g v') (hw' : p'.InGap g w') (hvw' : v' ≠ w') (a : Fin Q) :
    |M.diagonalMoment p v w a - M.diagonalMoment p' v' w' a| < η := by
  rcases lt_or_gt_of_ne hvw with h | h <;> rcases lt_or_gt_of_ne hvw' with h' | h'
  · exact hM.diagonalMoment_distance_ordered hD p p' g v w v' w' hv hw h hv' hw' h' a
  · rw [M.diagonalMoment_comm p' v' w' a]
    exact hM.diagonalMoment_distance_ordered hD p p' g v w w' v' hv hw h hw' hv' h' a
  · rw [M.diagonalMoment_comm p v w a]
    exact hM.diagonalMoment_distance_ordered hD p p' g w v v' w' hw hv h hv' hw' h' a
  · rw [M.diagonalMoment_comm p v w a, M.diagonalMoment_comm p' v' w' a]
    exact hM.diagonalMoment_distance_ordered hD p p' g w v w' v' hw hv h hw' hv' h' a

theorem observationLaw_threeGapConfiguration (M : EvaluationModel Q I X)
    (p : Face 2 I) (v : Fin 3 → I) (hv : ∀ g, p.InGap g (v g)) :
    M.observationLaw Face.threeGapShape (p.threeGapConfiguration v hv) = M.threeGapLaw p v := by
  simp only [observationLaw, threeGapLaw]
  rw [Face.threeGapConfiguration_pair p v hv]
  simp only [Face.threeGapConfiguration_external p v hv]

theorem Homogeneous.threeGapLaw_distance {M : EvaluationModel Q I X} {η : ℝ}
    (hM : M.Homogeneous D η) (hD : 3 ≤ D)
    (p p' : Face 2 I) (v v' : Fin 3 → I)
    (hv : ∀ g, p.InGap g (v g)) (hv' : ∀ g, p'.InGap g (v' g)) :
    lawDistance (M.threeGapLaw p v) (M.threeGapLaw p' v') < η := by
  rw [← M.observationLaw_threeGapConfiguration p v hv,
    ← M.observationLaw_threeGapConfiguration p' v' hv']
  exact hM.2 3 hD Face.threeGapShape _ _

theorem profileMarginal_threeGapLaw (M : EvaluationModel Q I X)
    (p : Face 2 I) (v : Fin 3 → I) (g : Fin 3) :
    profileMarginal (M.threeGapLaw p v) g = M.singleLaw p (v g) := by
  classical
  let : DecidableEq (Fin 3) := Classical.decEq _
  unfold profileMarginal threeGapLaw
  rw [← Palette.pushWeight_comp]
  rfl

end SingletonTransfer.Cherry.EvaluationModel
