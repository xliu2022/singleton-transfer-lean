module

public import SingletonTransfer.Cherry.ReservoirParameters
public import SingletonTransfer.Cherry.ReferenceShape

/-!
# A positive actual count fixed before the evaluation alphabet

A uniformly bounded ordered graph family with a positive weighted palette
seed occurs with a positive count in every sufficiently large evaluation
model. All target orders use the same first-five-index reference palette.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open WeightedKernel OrderedReservoir

universe u v
attribute [local instance] Classical.propDecidable

theorem exists_positive_evaluation_count
    {ι : Type v} (r : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (r i+2)))
    (mmax hmax E : ℕ)
    (hm : ∀ i, Fintype.card (Face 2 (Fin (r i+2))) ≤ mmax)
    (hr : ∀ i, r i ≤ hmax) (hE : ∀ i, (F i).edges.card ≤ E)
    {d σ s : ℝ} (hσ : 0 < σ) (hσone : σ < 1) (hs : 0 < s)
    (hseed : ∀ (C : Type) [Fintype C] (P : Palette 3 C) (μ : C → ℝ),
      Palette.IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ (d-σ) →
        ∃ i, s ≤ (F i).facePalette.homDensity P μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : ℕ, ∃ n : ℕ, 3 ≤ n ∧
      ∀ (X : Type u) [Fintype X], ∀ T : EvaluationModel Q (Fin n) X,
        T.CompletionDense d → ∃ i, ∃ f : Fin (r i+2) ↪o Fin n, c ≤ T.count (F i) f := by
  let c := reservoirCountFloor mmax E s
  refine ⟨c,reservoirCountFloor_pos mmax E hs,?_⟩
  intro Q
  obtain ⟨η,ζ,hη,hηζ,hησ,hζsmall,B,hB,hbaseLoss,herror⟩ :=
    exists_reservoir_parameters mmax hmax E Q hs hσ
  let L := order (hmax+2) B
  have hL : 5 ≤ L := ReferenceShape.five_le_order (by omega) (by omega)
  obtain ⟨n,hn⟩ := exists_homogeneous_evaluation_model Q (max 3 hmax) L hη
  refine ⟨n+3,by omega,?_⟩
  intro X _ T hT
  let j := Fin.castLEOrderEmb (show n ≤ n+3 by omega)
  obtain ⟨g,hg⟩ := hn X (T.reindex j)
  let U := (T.reindex j).reindex g
  have hU : U.CompletionDense d := (hT.reindex j).reindex g
  have hUh : U.Homogeneous (max 3 hmax) η := hg
  let p := U.threeGapLaw (ReferenceShape.pair hL) (ReferenceShape.external hL)
  let S := retainedProfiles p ζ
  have hret := U.retained_reference_palette_degree hU hUh (le_max_left _ _)
    (ReferenceShape.triple hL) (ReferenceShape.pair hL) (ReferenceShape.external hL)
    (ReferenceShape.inGap hL) hσ hσone (hη.le.trans hηζ.le) hηζ hησ hζsmall
  obtain ⟨hS,hmass,hprob,hdegree⟩ := hret
  obtain ⟨i,hi⟩ := hseed S (((U.relationPalette (ReferenceShape.triple hL)).profilePalette).induce S)
    (normalizedRestriction p S) hprob hdegree
  have horder : order (r i+2) B ≤ L := by
    exact Nat.mul_le_mul_right (B+1) (Nat.add_le_add_right (hr i) 3)
  let f := Fin.castLEOrderEmb horder
  let V := U.reindex f
  have hV : V.Homogeneous (max 3 hmax) η := hUh.reindex f
  have hsmall : 5 ≤ order (r i+2) B := ReferenceShape.five_le_order (by omega) (by omega)
  have hpV : V.threeGapLaw (ReferenceShape.pair hsmall) (ReferenceShape.external hsmall) = p := by
    rw [EvaluationModel.threeGapLaw_reindex, ReferenceShape.pair_cast, ReferenceShape.external_cast]
  have hRV : V.relationPalette (ReferenceShape.triple hsmall) =
      U.relationPalette (ReferenceShape.triple hL) := by
    rw [EvaluationModel.relationPalette_reindex, ReferenceShape.triple_cast]
  have hw : (3/4 : ℝ) ≤ mass p S := by
    change 1-σ/4 ≤ mass p S at hmass
    linarith only [hmass,hσone]
  obtain ⟨hbase,hpower⟩ := reservoir_power_lower mmax E
    (Fintype.card (Face 2 (Fin (r i+2)))) (F i).edges.card hs hw (hm i) (hE i) hη.le hbaseLoss
  have hcount := hV.count_ge_profile_seed (le_max_left _ _) ((hr i).trans (le_max_right _ _))
    hη.le hB (F i) (ReferenceShape.triple hsmall)
    (ReferenceShape.pair hsmall) (ReferenceShape.external hsmall) (ReferenceShape.inGap hsmall)
    S (by rw [hpV]; exact hS) (b := s)
    (by rw [hpV,hRV]; exact hi) (by rw [hpV]; exact hbase)
  rw [hpV] at hcount
  have herr : (Fintype.card (Face 2 (Fin (r i+2))) : ℝ) *
      (η + (r i : ℝ)*(Q : ℝ)*Real.sqrt (2/(B : ℝ)+4*η)) ≤ c := by
    calc
      _ ≤ (mmax : ℝ)*(η+(hmax : ℝ)*(Q : ℝ)*Real.sqrt (2/(B : ℝ)+4*η)) := by
        gcongr
        · exact Nat.cast_le.mpr (hm i)
        · exact Nat.cast_le.mpr (hr i)
      _ ≤ c := herror
  have hfinal : c ≤ V.count (F i) (target (r i+2) B) := by
    linarith only [hcount,hpower,herr]
  refine ⟨i,(((target (r i+2) B).trans f).trans g).trans j,?_⟩
  simpa only [V,U,EvaluationModel.count_reindex] using hfinal

end SingletonTransfer.Cherry
