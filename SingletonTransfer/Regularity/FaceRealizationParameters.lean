module

public import SingletonTransfer.Regularity.BoundedFaceRealizationCounting
public import SingletonTransfer.Regularity.RankFinalParameters

/-!
# Scheduled hierarchy parameters for all bounded face realizations

The fixed top tolerance precedes the full alphabet. All remaining positive
schedules are defined on arbitrary numerical alphabets. On an actual host
geometry they supply sharp profile balance and proportional counts of
genuine original-host embeddings with all prescribed retained classes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition

universe u v

attribute [local instance] Classical.propDecidable

structure FaceRealizationCountingParameters (r H : ℕ) (dmin : ℝ) where
  topError : ℝ
  topError_pos : 0 < topError
  lowerError : (ℕ → ℕ) → ℝ
  lowerError_pos : ∀ a, 0 < lowerError a
  tests : (ℕ → ℕ) → ℕ
  tests_pos : ∀ a, 0 < tests a
  cutoff : (ℕ → ℕ) → ℕ
  cutoff_pos : ∀ a, 0 < cutoff a
  coefficient : (ℕ → ℕ) → ℝ
  coefficient_pos : ∀ a, 0 < coefficient a
  count : ∀ (a : ℕ → ℕ) (n : ℕ), a 1 = 1 → (∀ j, 0 < a j) →
    cutoff a ≤ n →
    ∀ (I : Type) [Fintype I] [LinearOrder I] (V : I → Type u)
      [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [DecidableEq (Sigma V)],
      (∀ i, Fintype.card (V i) = n) →
      ∀ (P : Labeling V (r + 1) a) (G : KGraph (r + 2) (Sigma V)),
        RegularCells P (fun _ => 1) (fun _ => lowerError a) →
        (∀ p : Profile I (r + 1) a, (fiber P p).Nonempty) →
        ∀ h : ℕ, h ≤ H → ∀ (F : KGraph (r + 2) (Fin h)) (τ : Fin h → I)
          (labels : Finset (Fin h) → FacePalette.Profile (faceAlphabet (I := I) r a)),
          (∀ Y ∈ F.edges,
            (hierarchyFacePalette P G (tests a) topError dmin).RealizationAllows τ labels Y) →
          ∃ E : Finset (KGraph.Embedding F G),
            coefficient a * (n : ℝ) ^ h ≤ E.card ∧
            ∀ f ∈ E, ∀ j, (f j).fst = τ j

theorem nonempty_faceRealizationCountingParameters
    (r H : ℕ) {dmin : ℝ} (hdmin : 0 < dmin) :
    Nonempty (FaceRealizationCountingParameters.{u} r H dmin) := by
  obtain ⟨ε, hε, hparameters⟩ :=
    exists_top_tolerance_for_bounded_faceRealization_counting.{0, u} r H hdmin
  choose η hη Q hQ N hN c hc hcount using fun a : ℕ → ℕ =>
    hparameters (positiveCompletionAlphabet a) (positiveCompletionAlphabet_one a)
      (fun j _ => positiveCompletionAlphabet_pos a j)
  refine ⟨⟨ε, hε, η, hη, Q, hQ, N, hN, c, hc, ?_⟩⟩
  intro a n ha1 ha hn I instI instOrder V instV instNonempty instSigma hsize
    P G hreg hfull h hh F τ labels hallow
  have hnorm : positiveCompletionAlphabet a = a := by
    funext j
    unfold positiveCompletionAlphabet
    split
    next hj => simpa only [hj] using ha1.symm
    next _ => exact max_eq_right (ha j)
  have hproof := hcount a n hn
  rw [hnorm] at hproof
  exact hproof I V hsize P G hreg hfull h hh F τ labels hallow

namespace FaceRealizationCountingParameters

variable {r H : ℕ} {dmin : ℝ}

def testSchedule (E : FaceRealizationCountingParameters.{u} r H dmin)
    (a : ℕ → ℕ) (_t : ℕ) := E.tests a

def cutoffSchedule (E : FaceRealizationCountingParameters.{u} r H dmin)
    (a : ℕ → ℕ) (_t : ℕ) := E.cutoff a

def errorSchedule (E : FaceRealizationCountingParameters.{u} r H dmin)
    (σ : ℝ) (a : ℕ → ℕ) (t j : ℕ) : ℝ :=
  rankCompletionError r a 1 t (fun _ => E.lowerError a) σ j

theorem errorSchedule_pos (E : FaceRealizationCountingParameters.{u} r H dmin)
    {σ : ℝ} (hσ : 0 < σ) (a : ℕ → ℕ) (t j : ℕ) :
    0 < E.errorSchedule σ a t j :=
  rankCompletionError_pos r a 1 t (E.lowerError_pos a) hσ

theorem errorSchedule_le (E : FaceRealizationCountingParameters.{u} r H dmin)
    (σ : ℝ) (a : ℕ → ℕ) (t j : ℕ) : E.errorSchedule σ a t j ≤ E.lowerError a :=
  rankCompletionError_le r a 1 t (fun _ => E.lowerError a) σ j

theorem errorSchedule_counting_budget
    (E : FaceRealizationCountingParameters.{u} r H dmin)
    {σ : ℝ} (hσ : 0 < σ) (a : ℕ → ℕ) (t : ℕ) :
    (∑ j ∈ Finset.Icc 2 (r + 1), (t.choose j : ℝ) * E.errorSchedule σ a t j) *
      Nat.card (Profile (Fin t) (r + 1) a) ≤ σ := by
  have h := rankCompletionError_prefix_budget r a 1 t (fun _ => E.lowerError a) hσ
  exact h.trans (by linarith)

theorem good_balance (E : FaceRealizationCountingParameters.{u} r H dmin)
    {Host : Type v} (S : RankHostGeometry.{u, v} r Host)
    {σ β : ℝ} (hσ : 0 < σ) (hσone : σ < 1)
    (hgood : S.Good (E.tests S.alphabet)
      (E.errorSchedule σ S.alphabet (Fintype.card S.Index)) β) :
    BalancedProfiles S.hierarchy σ := by
  exact (hgood.tighten_balance (E.tests_pos _)
    (fun j _ => (E.errorSchedule_pos hσ _ _ j).le) hσone
    (E.errorSchedule_counting_budget hσ _ _)).2.2.2.1

theorem good_one_test (E : FaceRealizationCountingParameters.{u} r H dmin)
    {Host : Type v} (S : RankHostGeometry.{u, v} r Host) {σ β : ℝ}
    (hgood : S.Good (E.tests S.alphabet)
      (E.errorSchedule σ S.alphabet (Fintype.card S.Index)) β) :
    RegularCells S.hierarchy (fun _ => 1) (fun _ => E.lowerError S.alphabet) :=
  (hgood.1.one_test (E.tests_pos _)).mono_error
    (fun j _ => E.errorSchedule_le σ _ _ j)

def geometryPalette (E : FaceRealizationCountingParameters.{u} r H dmin)
    {Host : Type v} [DecidableEq Host] (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) :
    FacePalette (r + 2) S.Index (faceAlphabet r S.alphabet) :=
  hierarchyFacePalette S.hierarchy (G.clone S.embedding) (E.tests S.alphabet) E.topError dmin

private theorem embedding_comp_injective {A : Type} [DecidableEq A]
    {B : Type u} [DecidableEq B] {C : Type v} [DecidableEq C]
    {k : ℕ} {F : KGraph k A} {G : KGraph k B} {H : KGraph k C}
    (ι : KGraph.Embedding G H) :
    Function.Injective (fun f : KGraph.Embedding F G => ι.comp f) := by
  intro f g h
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      cases f with
      | mk f hfe =>
        cases g with
        | mk g hge =>
          have he : f = g := by
            funext x
            exact ι.injective (congrArg (fun e : KGraph.Embedding F H => e x) h)
          subst g
          rfl

theorem count_in_geometry (E : FaceRealizationCountingParameters.{u} r H dmin)
    {Host : Type v} [DecidableEq Host] (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) {σ β : ℝ}
    (hgood : S.Good (E.tests S.alphabet)
      (E.errorSchedule σ S.alphabet (Fintype.card S.Index)) β)
    (horder : E.cutoff S.alphabet ≤ S.order)
    (h : ℕ) (hh : h ≤ H) (F : KGraph (r + 2) (Fin h)) (τ : Fin h → S.Index)
    (labels : Finset (Fin h) → FacePalette.Profile (faceAlphabet r S.alphabet))
    (hallow : ∀ Y ∈ F.edges, (E.geometryPalette S G).RealizationAllows τ labels Y) :
    ∃ A : Finset (KGraph.Embedding F G),
      E.coefficient S.alphabet * (S.order : ℝ) ^ h ≤ A.card ∧
      ∀ f ∈ A, ∀ j, ∃ x : S.Vertex (τ j), f j = S.embedding ⟨τ j, x⟩ := by
  let : ∀ i, Nonempty (S.Vertex i) := fun i => Fintype.card_pos_iff.mp
    (by rw [S.class_card]; exact S.order_pos)
  obtain ⟨A, hA, htypes⟩ := E.count S.alphabet S.order S.alphabet_one
    S.alphabet_pos_all horder S.Index S.Vertex S.class_card S.hierarchy
    (G.clone S.embedding) (E.good_one_test S hgood) hgood.2.2.2.2.1 h hh F τ labels hallow
  let ι := G.cloneEmbedding S.embedding S.embedding.injective
  refine ⟨A.image (fun f => ι.comp f), ?_, ?_⟩
  · rw [Finset.card_image_of_injective A (embedding_comp_injective ι)]
    exact hA
  · intro f hf j
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    have ht := htypes g hg j
    cases hv : g j with
    | mk i x =>
      rw [hv] at ht
      change i = τ j at ht
      subst i
      refine ⟨x, ?_⟩
      change S.embedding (g j) = S.embedding ⟨τ j, x⟩
      rw [hv]

end FaceRealizationCountingParameters
end SingletonTransfer.Regularity.ComplexPartition
