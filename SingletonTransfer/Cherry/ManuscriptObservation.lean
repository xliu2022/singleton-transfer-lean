module

public import SingletonTransfer.Cherry.ShadowReservoirCounting
public import SingletonTransfer.Cherry.ManuscriptReservoirParameters
public import SingletonTransfer.Cherry.ReferenceShape

/-!
# The exact colour-independent observation bound

The output constant is precisely
`(((1 - σ/4)^m * s)/2)^E / 2`, with `m` the actual shadow bound.
Every original vertex remains in the increasing target embedding.
Only the index bound depends on the evaluation alphabet.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open WeightedKernel OrderedReservoir
open Finset
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

namespace EvaluationModel

/-- The same actual count, written without shifting the source order. -/
def countOn {Q h : ℕ} {I : Type u} [LinearOrder I] {X : Type v} [Fintype X]
    (M : EvaluationModel Q I X) (H : KGraph 3 (Fin h)) (f : Fin h ↪o I) : ℝ :=
  mean (piWeight (fun p : Face 2 (Fin h) => M.weight (Face.map f.toEmbedding p)))
    (fun x => ∏ e : H.edges,
      indicator (M.relation (Face.map f.toEmbedding ⟨e.val, H.uniform e.val e.property⟩))
        (fun i => M.evaluation
          (Face.map f.toEmbedding (KGraph.faceTuple e.val (H.uniform e.val e.property) i))
          (f (e.val.orderEmbOfFin (H.uniform e.val e.property) i))
          (x (KGraph.faceTuple e.val (H.uniform e.val e.property) i))))

theorem countOn_eq_count {Q r : ℕ} {I : Type u} [LinearOrder I] {X : Type v} [Fintype X]
    (M : EvaluationModel Q I X) (H : KGraph 3 (Fin (r + 2))) (f : Fin (r + 2) ↪o I) :
    M.countOn H f = M.count H f := rfl

end EvaluationModel

theorem exists_exact_shadow_evaluation_count
    {ι : Type v} (r : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (r i+2)))
    (mmax hmax E : ℕ)
    (hm : ∀ i, ((F i).edgeShadow 2).card ≤ mmax)
    (hr : ∀ i, r i ≤ hmax) (hE : ∀ i, (F i).edges.card ≤ E)
    {d σ s : ℝ} (hσ : 0 < σ) (hσone : σ < 1) (hs : 0 < s) (hsone : s ≤ 1)
    (hseed : ∀ (C : Type) [Fintype C] (P : Palette 3 C) (μ : C → ℝ),
      Palette.IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ (d-σ) →
        ∃ i, s ≤ (F i).facePalette.homDensity P μ) :
    ∀ Q : ℕ, ∃ n : ℕ, 3 ≤ n ∧
      ∀ (X : Type u) [Fintype X], ∀ T : EvaluationModel Q (Fin n) X,
        T.CompletionDense d → ∃ i, ∃ f : Fin (r i+2) ↪o Fin n, manuscriptCountFloor σ mmax E s ≤ T.count (F i) f := by
  let c := manuscriptCountFloor σ mmax E s
  let M := (hmax + 2).choose 2
  have hAmbient (i : ι) : Fintype.card (Face 2 (Fin (r i + 2))) ≤ M := by
    rw [Face.card, Fintype.card_fin]
    exact Nat.choose_le_choose 2 (Nat.add_le_add_right (hr i) 2)
  intro Q
  obtain ⟨η,ζ,hη,hηζ,hησ,hζsmall,B,hB,hbaseLoss,herror⟩ :=
    exists_manuscript_reservoir_parameters M hmax mmax E Q hs hσ hσone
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
  have hw : 1 - σ / 4 ≤ mass p S := hmass
  obtain ⟨hbase,hpower⟩ := manuscript_reservoir_power_lower M mmax E
    ((F i).edgeShadow 2).card (Fintype.card (Face 2 (Fin (r i+2)))) (F i).edges.card
    hs hsone hσ hσone hw (hm i) (hAmbient i) (hE i) hη.le hbaseLoss
  have hcount := hV.count_ge_shadow_profile_seed (le_max_left _ _) ((hr i).trans (le_max_right _ _))
    hη.le hB (F i) (ReferenceShape.triple hsmall)
    (ReferenceShape.pair hsmall) (ReferenceShape.external hsmall) (ReferenceShape.inGap hsmall)
    S (by rw [hpV]; exact hS) (b := s)
    (by rw [hpV,hRV]; exact hi) (by rw [hpV]; exact hbase)
  rw [hpV] at hcount
  have herr : (Fintype.card (Face 2 (Fin (r i+2))) : ℝ) *
      (η + (r i : ℝ)*(Q : ℝ)*Real.sqrt (2/(B : ℝ)+4*η)) ≤ c := by
    calc
      _ ≤ (M : ℝ)*(η+(hmax : ℝ)*(Q : ℝ)*Real.sqrt (2/(B : ℝ)+4*η)) := by
        gcongr
        · exact Nat.cast_le.mpr (hAmbient i)
        · exact Nat.cast_le.mpr (hr i)
      _ ≤ c := herror
  have hfinal : c ≤ V.count (F i) (target (r i+2) B) := by
    linarith only [hcount,hpower,herr]
  refine ⟨i,(((target (r i+2) B).trans f).trans g).trans j,?_⟩
  simpa only [V,U,EvaluationModel.count_reindex] using hfinal


/-- Manuscript Lemma 6.3 with the maxima of the actual finite list. -/
theorem exists_evaluation_count_at_manuscript_constants
    {ι : Type v} [Fintype ι] (r : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (r i + 2)))
    {d σ s : ℝ} (hσ : 0 < σ) (hσone : σ < 1) (hs : 0 < s) (hsone : s ≤ 1)
    (hseed : ∀ (C : Type) [Fintype C] (P : Palette 3 C) (μ : C → ℝ),
      Palette.IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ (d - σ) →
        ∃ i, s ≤ (F i).facePalette.homDensity P μ) :
    let m := univ.sup fun i => ((F i).edgeShadow 2).card
    let E := univ.sup fun i => (F i).edges.card
    ∀ Q : ℕ, ∃ n : ℕ, 3 ≤ n ∧
      ∀ (X : Type u) [Fintype X], ∀ T : EvaluationModel Q (Fin n) X,
        T.CompletionDense d → ∃ i, ∃ f : Fin (r i + 2) ↪o Fin n,
          (((1 - σ / 4)^m * s / 2)^E / 2) ≤ T.count (F i) f := by
  exact exists_exact_shadow_evaluation_count r F
    (univ.sup fun i => ((F i).edgeShadow 2).card) (univ.sup r)
    (univ.sup fun i => (F i).edges.card)
    (fun i => le_sup (f := fun j => ((F j).edgeShadow 2).card) (mem_univ i))
    (fun i => le_sup (f := r) (mem_univ i))
    (fun i => le_sup (f := fun j => (F j).edges.card) (mem_univ i))
    hσ hσone hs hsone hseed

/-- The same bound for the original, unshifted target orders; isolated
vertices are retained in the increasing embedding. -/
theorem exists_evaluation_count_at_manuscript_constants_order
    {ι : Type v} [Fintype ι] (h : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (h i)))
    (hF : ∀ i, (F i).edges.Nonempty)
    {d σ s : ℝ} (hσ : 0 < σ) (hσone : σ < 1) (hs : 0 < s) (hsone : s ≤ 1)
    (hseed : ∀ (C : Type) [Fintype C] (P : Palette 3 C) (μ : C → ℝ),
      Palette.IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ (d - σ) →
        ∃ i, s ≤ (F i).facePalette.homDensity P μ) :
    let m := univ.sup fun i => ((F i).edgeShadow 2).card
    let E := univ.sup fun i => (F i).edges.card
    ∀ Q : ℕ, ∃ n : ℕ, 3 ≤ n ∧
      ∀ (X : Type u) [Fintype X], ∀ T : EvaluationModel Q (Fin n) X,
        T.CompletionDense d → ∃ i, ∃ f : Fin (h i) ↪o Fin n,
          (((1 - σ / 4)^m * s / 2)^E / 2) ≤ T.countOn (F i) f := by
  have hh (i : ι) : 2 ≤ h i := by
    obtain ⟨e, he⟩ := hF i
    have hc := card_le_univ e
    rw [(F i).uniform e he, Fintype.card_fin] at hc
    omega
  obtain ⟨r, hr⟩ : ∃ r : ι → ℕ, h = fun i => r i + 2 := by
    refine ⟨fun i => h i - 2, funext fun i => ?_⟩
    exact (Nat.sub_add_cancel (hh i)).symm
  subst h
  simpa only [EvaluationModel.countOn_eq_count] using
    exists_evaluation_count_at_manuscript_constants r F hσ hσone hs hsone hseed

end SingletonTransfer.Cherry
