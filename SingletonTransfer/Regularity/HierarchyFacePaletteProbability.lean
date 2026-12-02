module

public import SingletonTransfer.Regularity.HierarchyFacePalette
public import SingletonTransfer.Regularity.ComplexProfileSampling
public import SingletonTransfer.Regularity.EquitableProfileExtraction

/-!
# Exact uniform profile probabilities of the actual hierarchy face palette

The independent proper-face label experiment is the uniform complete
hierarchy profile experiment with its unique unary coordinates removed.
On each source face its allowed probability is exactly the fraction of
regular dense local hierarchy profiles, including the genuine cell sizes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {r : ℕ} {a : ℕ → ℕ}

def faceLocalRegular (P : Labeling V (r + 1) a)
    (G : KGraph (r + 2) (Sigma V)) (Q : ℕ) (ε : ℝ) (e : Face (r + 2) I)
    (p : Profile e.val (r + 1) a) : Prop :=
  let Ω := fiber (P.restrict e.val) p
  Ω.Nonempty ∧ RegularOn (Ω ∩ hostRelation G e.val) Ω (FaceTest Q e)
    (relativeDensity (Ω ∩ hostRelation G e.val) Ω) ε

def faceLocalDenseProfiles (P : Labeling V (r + 1) a)
    (G : KGraph (r + 2) (Sigma V)) (Q : ℕ) (ε dmin : ℝ) (e : Face (r + 2) I) :
    Finset (Profile e.val (r + 1) a) :=
  Finset.univ.filter fun p => faceLocalRegular P G Q ε e p ∧
    dmin ≤ relativeDensity
      (fiber (P.restrict e.val) p ∩ hostRelation G e.val) (fiber (P.restrict e.val) p)

@[simp] theorem mem_faceLocalDenseProfiles (P : Labeling V (r + 1) a)
    (G : KGraph (r + 2) (Sigma V)) (Q : ℕ) (ε dmin : ℝ) (e : Face (r + 2) I)
    (p : Profile e.val (r + 1) a) :
    p ∈ faceLocalDenseProfiles P G Q ε dmin e ↔
      faceLocalRegular P G Q ε e p ∧
      dmin ≤ relativeDensity
        (fiber (P.restrict e.val) p ∩ hostRelation G e.val) (fiber (P.restrict e.val) p) := by
  simp only [faceLocalDenseProfiles, Finset.mem_filter, Finset.mem_univ, true_and]

theorem hierarchyFacePalette_mem_of_complexProfile (P : Labeling V (r + 1) a)
    (ha1 : a 1 = 1) (G : KGraph (r + 2) (Sigma V)) (Q : ℕ) (ε dmin : ℝ)
    (e : Face (r + 2) I) (p : Profile I (r + 1) a) :
    FacePalette.restrict _ (toFaceProfile p) e ∈
        (hierarchyFacePalette P G Q ε dmin).allowed e ↔
      restrictProfile p e.val ∈ faceLocalDenseProfiles P G Q ε dmin e := by
  rw [mem_hierarchyFacePalette_restrict P ha1, ofFaceProfile_toFaceProfile,
    mem_faceLocalDenseProfiles]
  simp only [faceLocalRegular, fiber_restrict_eq_relation, and_assoc]

theorem hierarchyFacePalette_edgeProbability (P : Labeling V (r + 1) a)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j)
    (G : KGraph (r + 2) (Sigma V)) (Q : ℕ) (ε dmin : ℝ) (e : Face (r + 2) I) :
    (hierarchyFacePalette P G Q ε dmin).edgeProbability
      (fun J => uniformWeight (faceAlphabet r a J)) e =
      ProfileMass.fraction (faceLocalDenseProfiles P G Q ε dmin e) := by
  let B := hierarchyFacePalette P G Q ε dmin
  let : ∀ J : ProperFace (r + 2) I, Nonempty (faceAlphabet r a J) :=
    fun J => ⟨⟨0, ha J.val.card (Finset.mem_Icc.mpr
      ⟨by have := J.property; omega, by have := J.property; omega⟩)⟩⟩
  have hmean := B.mean_allowed_profile (fun J => uniformWeight (faceAlphabet r a J))
    (fun _ => isProbabilityWeight_uniformWeight) e
  rw [mean_pi_uniform_eq_average] at hmean
  rw [← hmean]
  have htransport := average_equiv (faceProfileEquiv (I := I) ha1)
    (fun p => if e.val ∈ (B.graphOfProfile p).edges then (1 : ℝ) else 0)
  rw [← htransport]
  calc
    _ = average (fun p : Profile I (r + 1) a =>
        indicator (faceLocalDenseProfiles P G Q ε dmin e) (restrictProfile p e.val)) := by
      congr 1
      funext p
      change (if e.val ∈ (B.graphOfProfile (toFaceProfile p)).edges then (1 : ℝ) else 0) = _
      have hiff : FacePalette.restrict _ (toFaceProfile p) e ∈ B.allowed e ↔
          restrictProfile p e.val ∈ faceLocalDenseProfiles P G Q ε dmin e :=
        hierarchyFacePalette_mem_of_complexProfile P ha1 G Q ε dmin e p
      simp only [B.mem_graphOfProfile, hiff, indicator]
      split_ifs <;> rfl
    _ = _ := average_restrictProfile_bad ha e.val _

theorem faceLocalDenseProfiles_eq_retained (P : Labeling V (r + 1) a)
    (G : KGraph (r + 2) (Sigma V)) (Q : ℕ) (ε dmin : ℝ) (e : Face (r + 2) I) :
    faceLocalDenseProfiles P G Q ε dmin e =
      ProfileMass.retainedProfiles (ofAssignment (P.restrict e.val)) Finset.univ
        (hostRelation G e.val) (faceLocalRegular P G Q ε e) dmin := by
  ext p
  rw [mem_faceLocalDenseProfiles, ProfileMass.mem_retainedProfiles]
  apply and_congr_right
  intro hp
  have hΩ : (0 : ℝ) < (fiber (P.restrict e.val) p).card := Nat.cast_pos.mpr hp.1.card_pos
  have hhost : ProfileMass.fiber (ofAssignment (P.restrict e.val))
      (hostRelation G e.val) p = fiber (P.restrict e.val) p ∩ hostRelation G e.val := by
    ext x
    simp only [ProfileMass.mem_fiber, Finset.mem_inter, mem_fiber, and_comm]
  have hfiber : ProfileMass.fiber (ofAssignment (P.restrict e.val)) Finset.univ p =
      fiber (P.restrict e.val) p := by
    ext x
    simp only [ProfileMass.mem_fiber, Finset.mem_univ, true_and, mem_fiber]
  rw [hfiber, hhost, relativeDensity]
  have hinter : (fiber (P.restrict e.val) p ∩ hostRelation G e.val) ∩
      fiber (P.restrict e.val) p = fiber (P.restrict e.val) p ∩ hostRelation G e.val := by
    exact Finset.inter_eq_left.mpr Finset.inter_subset_left
  rw [hinter]
  exact le_div_iff₀ hΩ

theorem hierarchyFacePalette_edgeProbability_eq_retained
    (P : Labeling V (r + 1) a) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j)
    (G : KGraph (r + 2) (Sigma V)) (Q : ℕ) (ε dmin : ℝ) (e : Face (r + 2) I) :
    (hierarchyFacePalette P G Q ε dmin).edgeProbability
      (fun J => uniformWeight (faceAlphabet r a J)) e =
      ProfileMass.fraction
        (ProfileMass.retainedProfiles (ofAssignment (P.restrict e.val)) Finset.univ
          (hostRelation G e.val) (faceLocalRegular P G Q ε e) dmin) := by
  rw [hierarchyFacePalette_edgeProbability P ha1 ha, faceLocalDenseProfiles_eq_retained]

end SingletonTransfer.Regularity.ComplexPartition
