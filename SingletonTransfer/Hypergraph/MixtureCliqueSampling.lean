module

public import SingletonTransfer.Hypergraph.Faces
public import SingletonTransfer.Palette.CliqueSampling
public import SingletonTransfer.Weighted.BoxMean
public import SingletonTransfer.Weighted.CliqueMarginals
public import SingletonTransfer.Weighted.Sections
public import SingletonTransfer.Weighted.CoordinateSlices
public import SingletonTransfer.Weighted.SetSections

/-! # Consistent clique sampling from a single random hypergraph

The same graph is used for every face of a sampled tuple. The failure union
bound counts unordered position faces, so its coefficient is exactly binomial.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators
open WeightedKernel

attribute [local instance] Classical.propDecidable

universe u v

variable {k T : ℕ} {A : Type u} [Fintype A] [DecidableEq A]

def faceEnumeration (e : Face k (Fin T)) : Fin k ↪ Fin T :=
  (e.val.orderEmbOfFin e.property).toEmbedding

theorem image_faceEnumeration (e : Face k (Fin T)) :
    Finset.univ.image (faceEnumeration e) = e.val := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact e.val.orderEmbOfFin_mem e.property j
  · intro hi
    exact ⟨(e.val.orderIsoOfFin e.property).symm ⟨i, hi⟩,
      congrArg Subtype.val ((e.val.orderIsoOfFin e.property).apply_symm_apply ⟨i, hi⟩)⟩

omit [Fintype A] in
theorem tupleEdge_comp_faceEnumeration (t : Fin T → A) (e : Face k (Fin T)) :
    tupleEdge (t ∘ faceEnumeration e) = e.val.image t := by
  simp only [tupleEdge, ← Finset.image_image, image_faceEnumeration]

theorem completeTuple_iff_faces (G : KGraph k A) (t : Fin T → A) :
    Palette.IsCompleteTuple G.toPalette t ↔
      ∀ e : Face k (Fin T), e.val.image t ∈ G.edges := by
  classical
  constructor
  · intro ht e
    have h := ht (faceEnumeration e)
    rw [mem_toPalette] at h
    simpa only [tupleEdge_comp_faceEnumeration] using h
  · intro ht f
    let e : Face k (Fin T) := ⟨Finset.univ.image f, by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]⟩
    have h := ht e
    rw [mem_toPalette]
    simpa only [e, tupleEdge, Finset.image_image] using h

theorem clique_failure_le_sum_faces (G : KGraph k A) {μ : A → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (i : Fin T) (a : A) :
    1 - fixedSuccess μ (Palette.completeTuples G.toPalette T) i a ≤
      ∑ e : Face k (Fin T), Palette.fixedFailure G.toPalette μ (faceEnumeration e) i a := by
  classical
  let C := Palette.completeTuples G.toPalette T
  let B (e : Face k (Fin T)) : Finset (Fin T → A) :=
    Finset.univ.filter fun t => t ∘ faceEnumeration e ∉ G.toPalette.tuples
  have hsub : Cᶜ ⊆ Finset.univ.biUnion B := by
    intro t ht
    have hn : ¬ ∀ e : Face k (Fin T), e.val.image t ∈ G.edges := by
      simpa only [Finset.mem_compl, C, Palette.mem_completeTuples, completeTuple_iff_faces] using ht
    obtain ⟨e, he⟩ := not_forall.mp hn
    apply Finset.mem_biUnion.mpr
    refine ⟨e, Finset.mem_univ e, ?_⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, mem_toPalette,
      tupleEdge_comp_faceEnumeration]
    exact he
  have hprob := isProbabilityWeight_fixedWeight hμ i a
  have hle := (mass_mono hprob.1 hsub).trans (mass_biUnion_le hprob.1 Finset.univ B)
  rw [mass_compl_eq_one_sub hprob] at hle
  have he (e : Face k (Fin T)) : mass (fixedWeight μ i a) (B e) =
      Palette.fixedFailure G.toPalette μ (faceEnumeration e) i a := by
    unfold Palette.fixedFailure mass
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> simp_all
  simp_rw [he] at hle
  exact hle

variable {Ω : Type v} [Fintype Ω]

def mixtureCliqueTuples (G : Ω → KGraph k A) (T : ℕ) : Finset (Fin T → A) :=
  Finset.univ.filter fun t => ∃ ω, Palette.IsCompleteTuple (G ω).toPalette t

@[simp] theorem mem_mixtureCliqueTuples (G : Ω → KGraph k A) (t : Fin T → A) :
    t ∈ mixtureCliqueTuples G T ↔ ∃ ω, Palette.IsCompleteTuple (G ω).toPalette t := by
  simp only [mixtureCliqueTuples, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mixtureCliqueTuples_comp (G : Ω → KGraph k A) (σ : Equiv.Perm (Fin T))
    (t : Fin T → A) (ht : t ∈ mixtureCliqueTuples G T) :
    t ∘ σ ∈ mixtureCliqueTuples G T := by
  obtain ⟨ω, hω⟩ := (mem_mixtureCliqueTuples G t).mp ht
  exact (mem_mixtureCliqueTuples G _).mpr ⟨ω, hω.comp σ⟩

theorem fixedSuccess_mixtureCliqueTuples_lower (G : Ω → KGraph k A)
    {μ : A → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    {ν : Ω → ℝ} (hν : Palette.IsProbabilityWeight ν) {δ : ℝ}
    (i : Fin T) (a : A)
    (hfail : ∀ e : Face k (Fin T),
      mean ν (fun ω => Palette.fixedFailure (G ω).toPalette μ (faceEnumeration e) i a) ≤ δ) :
    1 - (T.choose k : ℝ) * δ ≤ fixedSuccess μ (mixtureCliqueTuples G T) i a := by
  have hsub (ω : Ω) : Palette.completeTuples (G ω).toPalette T ⊆ mixtureCliqueTuples G T := by
    intro t ht
    exact (mem_mixtureCliqueTuples G t).mpr ⟨ω, (Palette.mem_completeTuples _ _).mp ht⟩
  have hle (ω : Ω) : 1 - fixedSuccess μ (mixtureCliqueTuples G T) i a ≤
      ∑ e : Face k (Fin T), Palette.fixedFailure (G ω).toPalette μ (faceEnumeration e) i a := by
    have hs : fixedSuccess μ (Palette.completeTuples (G ω).toPalette T) i a ≤
        fixedSuccess μ (mixtureCliqueTuples G T) i a :=
      Finset.sum_le_sum_of_subset_of_nonneg (hsub ω)
        (fun t _ _ => fixedWeight_nonneg hμ.1 i a t)
    exact (sub_le_sub_left hs 1).trans (clique_failure_le_sum_faces (G ω) hμ i a)
  have havg := mean_mono hν.1 hle
  rw [mean_const hν, mean_sum] at havg
  have hb := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hfail e)
  simp only [Finset.sum_const, Finset.card_univ, Face.card, Fintype.card_fin,
    nsmul_eq_mul] at hb
  linarith only [havg.trans hb]

end SingletonTransfer.KGraph
