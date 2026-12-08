module

public import SingletonTransfer.Structure.AnchorCrossRule
public import SingletonTransfer.Structure.AnchorLabelMoments

/-! # Deterministic cross-root rules and genuine edge coins -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph Hypergraphon MeasureTheory
open scoped BigOperators unitInterval
attribute [local instance] Classical.propDecidable

universe u v
variable {k q : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

theorem tupleRootMeeting_permuted (perm : Equiv.Perm (Fin q)) (label : Fin k → JoinLabel q) :
    TupleRootMeeting (fun i => permutedRootLabel perm (label i)) ↔ Palette.HasRoot label := by
  constructor
  · rintro ⟨i, hi⟩
    cases hl : label i with
    | inl z => exact False.elim (hi (by simp only [hl, permutedRootLabel, Sum.elim_inl]))
    | inr c => exact ⟨i, c, hl⟩
  · rintro ⟨i, c, hi⟩
    exact ⟨i, by simp [permutedRootLabel, hi]⟩

theorem tupleRootDistinct_permuted (perm : Equiv.Perm (Fin q)) (label : Fin k → JoinLabel q) :
    TupleRootDistinct (fun i => permutedRootLabel perm (label i)) ↔ Palette.DistinctRoots label := by
  constructor
  · intro h i j c hi hj
    exact h i j (by simp [permutedRootLabel, hi, hj]) (by simp [permutedRootLabel, hi])
  · intro h i j hij hi
    cases hl : label i with
    | inl z => exact False.elim (hi (by simp only [hl, permutedRootLabel, Sum.elim_inl]))
    | inr c =>
        have hj := (permutedRootLabel_eq_some perm (label j) (perm.symm c)).mp
          (by simpa only [hl, permutedRootLabel, Sum.elim_inr] using hij.symm)
        exact h i j c hl (by simpa only [perm.apply_symm_apply] using hj)

theorem kernelJoin_value_rootRule (W : Hypergraphon k Ω)
    (x : Coordinates k (Fin k) (KernelJoinVertex q Ω)) (perm : Equiv.Perm (Fin q))
    (hroot : TupleRootMeeting (fun i => permutedRootLabel perm (x.1 i).2)) :
    (W.kernelJoin q).value x =
      if TupleRootDistinct (fun i => permutedRootLabel perm (x.1 i).2) then 1 else 0 := by
  have hh : Palette.HasRoot (kernelJoinLabels x) :=
    (tupleRootMeeting_permuted perm (kernelJoinLabels x)).mp hroot
  change (if Palette.HasRoot (kernelJoinLabels x) then
    if Palette.DistinctRoots (kernelJoinLabels x) then (1 : ℝ) else 0 else _) = _
  simp only [hh, ite_true, ← tupleRootDistinct_permuted perm (kernelJoinLabels x)]
  rfl

theorem edgeCoin_lt_one_ae (μ : Measure Ω) [IsProbabilityMeasure μ] (e : EdgeSet k V) :
    ∀ᵐ x : SampleSpace k V Ω ∂sampleMeasure μ, (x.2 e : ℝ) < 1 := by
  have hu : ∀ᵐ u : I ∂volume, (u : ℝ) < 1 := by
    filter_upwards [(volume : Measure I).ae_ne 1] with u hu
    apply lt_of_le_of_ne u.property.2
    exact fun h => hu (Subtype.ext h)
  have hm : MeasurePreserving (fun x : SampleSpace k V Ω => x.2 e)
      (sampleMeasure μ) (volume : Measure I) :=
    (measurePreserving_eval (fun _ : EdgeSet k V => (volume : Measure I)) e).comp
      measurePreserving_snd
  exact hm.quasiMeasurePreserving.ae hu

omit [Fintype V] [DecidableEq V] in
theorem sampleEdgeIndicator_eq_of_zero_or_one (W : Hypergraphon k Ω) (e : EdgeSet k V)
    (x : SampleSpace k V Ω) (hc : (x.2 e : ℝ) < 1)
    (hW : W.edgeValue e x.1 = 0 ∨ W.edgeValue e x.1 = 1) :
    W.sampleEdgeIndicator e.val x = W.edgeValue e x.1 := by
  rcases hW with hz | ho
  · have hn : ¬(x.2 e : ℝ) < 0 := not_lt.mpr (x.2 e).property.1
    simp only [sampleEdgeIndicator, dite_eq_left e.property, hz, ite_eq_right hn]
  · simp only [sampleEdgeIndicator, dite_eq_left e.property, ho, ite_eq_left hc]

end SingletonTransfer.Structure.AnchorWitnessSampling
