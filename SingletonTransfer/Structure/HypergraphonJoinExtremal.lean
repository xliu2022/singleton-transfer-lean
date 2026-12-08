module

public import SingletonTransfer.Structure.HypergraphonJoinHomFormula
public import SingletonTransfer.Structure.HypergraphonJoinDensity
public import SingletonTransfer.Structure.OptimalMasses

/-!
# Joining actual forbidden-family-free kernels

The exact manuscript obstruction is excluded by every measurable join over a
genuinely free data kernel. At the proved optimal masses an extremal data kernel
therefore produces an actual extremal kernel for that one obstruction.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory KGraph Palette
open scoped BigOperators

universe u v w
variable {k q : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {ι : Type v} {C : ι → Type w}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
attribute [local instance] Classical.propDecidable

/-- Actual free data kernels give zero density of the exact single forbidden graph. -/
theorem kernelJoin_forbidden_homDensity_zero
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hk : 3 ≤ k) (q : ℕ) (hq : forbiddenThreshold k C ≤ q)
    (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hfree : ∀ i, W.homDensity μ (F i) = 0)
    (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) :
    (W.kernelJoin q).homDensity (kernelJoinMeasure μ q b w)
      (forbiddenGraph F hF hk q hq) = 0 := by
  rw [kernelJoin_homDensity _ _ _ _ _ hb hw hmass]
  apply Finset.sum_eq_zero
  intro l _
  split
  next hl =>
    let H := forbiddenGraph F hF hk q hq
    let S := rootDataColors l
    have hcontains : ∃ i, Nonempty (KGraph.Hom (F i) (H.induce S)) := by
      by_contra hno
      have hdata : HomFreeFamily F (H.induce S) := fun i hi => hno ⟨i, hi⟩
      have hdef := (homFreeFamily_iff_deficient F (H.induce S)).mp hdata
      have heq : (H.induce S).toPalette = H.toPalette.induce S := by
        simp only [KGraph.induce, KGraph.toPalette_clone, Palette.induce]
      rw [heq] at hdef
      exact forbiddenGraph_palette_not_hom_to_rootClass F hF hk q hq
        ((H.toPalette.induce S).rootExtension q) (hdef.rootExtension q)
        ⟨rootLabellingHom H.toPalette l hl⟩
    obtain ⟨i, ⟨f⟩⟩ := hcontains
    have hz := W.homDensity_zero_of_graphHom f μ (hfree i)
    rw [hz, mul_zero]
  next => rfl

omit [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem kernelJoin_edgeDensity_optimal (W : Hypergraphon k Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a : ℝ}
    (M : OptimalJoinMasses q k a) (hq : 0 < q) (hext : W.edgeDensity μ = a) :
    (W.kernelJoin q).edgeDensity (kernelJoinMeasure μ q M.dataMass M.rootMass) = phi q k a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hs0 : 0 ≤ 1 - M.dataMass := by nlinarith only [M.sum_one, M.root_pos]
  have hs1 : 1 - M.dataMass ≤ 1 := by linarith only [M.data_pos]
  have hw : (1 - M.dataMass) / (q : ℝ) = M.rootMass := by
    apply (div_eq_iff (ne_of_gt hq')).mpr
    nlinarith only [M.sum_one]
  have h := W.kernelJoin_edgeDensity_phiObjective μ hq (1-M.dataMass) hs0 hs1
  simpa only [sub_sub_cancel, hw, hext, M.maximizes] using h

/-- An extremal data kernel yields a genuine extremal kernel for the manuscript's exact `H`. -/
theorem kernelJoin_extremal
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hk : 3 ≤ k) (q : ℕ) (hq : forbiddenThreshold k C ≤ q)
    (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hfree : ∀ i, W.homDensity μ (F i) = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density F)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density F)) :
    (W.kernelJoin q).homDensity (kernelJoinMeasure μ q M.dataMass M.rootMass)
        (forbiddenGraph F hF hk q hq) = 0 ∧
      (W.kernelJoin q).edgeDensity (kernelJoinMeasure μ q M.dataMass M.rootMass) =
        OrdinaryDensity.density (fun _ : Unit => forbiddenGraph F hF hk q hq) := by
  have hprop := proposition_2_3.{v, w, 0} F hF hk q hq
  refine ⟨kernelJoin_forbidden_homDensity_zero F hF hk q hq W μ hfree
    M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one, ?_⟩
  rw [W.kernelJoin_edgeDensity_optimal μ M (by have := hprop.1; omega) hext]
  exact hprop.2.2.2.2.2.1.symm

end SingletonTransfer.Structure.Hypergraphon
