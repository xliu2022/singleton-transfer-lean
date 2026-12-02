module

public import SingletonTransfer.Regularity.FaceRealizationCounting
public import SingletonTransfer.Regularity.LowerErrorBudget
public import SingletonTransfer.Hypergraph.EdgeDensity

/-!
# One counting scale for every bounded finite face realization

The source order bound and positive top density fix one top tolerance
before any hierarchy alphabet. A later alphabet fixes all remaining
parameters, uniformly for every source graph of the bounded order.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition

universe u v

attribute [local instance] Classical.propDecidable

private theorem realizationAllows_mono
    {I : Type u} [Fintype I] [DecidableEq I] {k : ℕ}
    {C : ProperFace k I → Type v} {B B' : FacePalette k I C}
    {J : Type} [Fintype J] [DecidableEq J] {τ : J → I}
    {labels : Finset J → FacePalette.Profile C} {E : Finset J}
    (hsub : ∀ e, B.allowed e ⊆ B'.allowed e)
    (hE : B.RealizationAllows τ labels E) : B'.RealizationAllows τ labels E := by
  obtain ⟨hcard, p, hp, hlabels⟩ := hE
  refine ⟨hcard, p, ?_, hlabels⟩
  let e : Face k I := ⟨E.image τ, (B.graphOfProfile p).uniform _ hp⟩
  exact (B'.mem_graphOfProfile p e).mpr (hsub e ((B.mem_graphOfProfile p e).mp hp))

theorem exists_top_tolerance_for_bounded_faceRealization_counting
    (r H : ℕ) {dmin : ℝ} (hdmin : 0 < dmin) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℕ → ℕ), a 1 = 1 →
      (∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j) →
      ∃ η : ℝ, 0 < η ∧ ∃ Q : ℕ, 0 < Q ∧ ∃ N : ℕ, 0 < N ∧
      ∃ c : ℝ, 0 < c ∧
        ∀ n : ℕ, N ≤ n →
          ∀ (I : Type u) [Fintype I] [LinearOrder I] (V : I → Type v)
            [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [DecidableEq (Sigma V)],
            (∀ i, Fintype.card (V i) = n) →
            ∀ (P : Labeling V (r + 1) a) (G : KGraph (r + 2) (Sigma V)),
              RegularCells P (fun _ => 1) (fun _ => η) →
              (∀ p : Profile I (r + 1) a, (fiber P p).Nonempty) →
              ∀ h : ℕ, h ≤ H → ∀ (F : KGraph (r + 2) (Fin h)) (τ : Fin h → I)
                (labels : Finset (Fin h) → FacePalette.Profile (faceAlphabet (I := I) r a)),
                (∀ E ∈ F.edges,
                  (hierarchyFacePalette P G Q ε dmin).RealizationAllows τ labels E) →
                ∃ E : Finset (KGraph.Embedding F G),
                  c * (n : ℝ) ^ h ≤ E.card ∧
                  ∀ f ∈ E, ∀ j, (f j).fst = τ j := by
  let T := Σ h : Fin (H + 1), KGraph (r + 2) (Fin h.val)
  choose ε hε hparameters using fun t : T =>
    exists_top_tolerance_for_faceRealization_counting.{0, u, v} r t.2 hdmin
  refine ⟨finiteLowerBound ε, finiteLowerBound_pos ε hε, ?_⟩
  intro a ha1 ha
  choose η hη Q hQ N hN hcount using fun t : T => hparameters t a ha1 ha
  let Qall := (∑ t : T, Q t) + 1
  let Nall := (∑ t : T, N t) + 1
  let coeff (t : T) := faceRealizationCopyCoefficient t.2 a dmin
  have hcoeff : ∀ t, 0 < coeff t := by
    intro t
    apply faceRealizationCopyCoefficient_pos t.2 a _ hdmin
    intro j hj hjr
    by_cases hj1 : j = 1
    · simpa only [hj1, ha1] using Nat.zero_lt_one
    · exact ha j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hQall (t : T) : Q t ≤ Qall :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans
      (Nat.le_succ _)
  have hNall (t : T) : N t ≤ Nall :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans
      (Nat.le_succ _)
  refine ⟨finiteLowerBound η, finiteLowerBound_pos η hη,
    Qall, Nat.succ_pos _, Nall, Nat.succ_pos _,
    finiteLowerBound coeff, finiteLowerBound_pos coeff hcoeff, ?_⟩
  intro n hn I instIndex instOrder V instVertex instNonempty instSigma hsize
    P G hreg hfull h hh F τ labels hallow
  let t : T := ⟨⟨h, Nat.lt_succ_of_le hh⟩, F⟩
  have hreg' : RegularCells P (fun _ => 1) (fun _ => η t) := by
    intro p X hX hXr hΩ
    exact (hreg p X hX hXr hΩ).mono_error (finiteLowerBound_le η t)
  have hallow' (Y : Finset (Fin h)) (hY : Y ∈ F.edges) :
      (hierarchyFacePalette P G (Q t) (ε t) dmin).RealizationAllows τ labels Y :=
    realizationAllows_mono
      (hierarchyFacePalette_mono_tolerance P G (hQ t) (hQall t) (finiteLowerBound_le ε t))
      (hallow Y hY)
  obtain ⟨E, hE, htypes⟩ := hcount t n ((hNall t).trans hn) I V hsize
    P G hreg' hfull τ labels hallow'
  refine ⟨E, ?_, htypes⟩
  have hsmall := mul_le_mul_of_nonneg_right (finiteLowerBound_le coeff t)
    (pow_nonneg (Nat.cast_nonneg n) h)
  apply hsmall.trans
  simpa only [Fintype.card_fin] using hE

end SingletonTransfer.Regularity.ComplexPartition
