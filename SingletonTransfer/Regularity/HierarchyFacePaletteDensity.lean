module

public import SingletonTransfer.Regularity.HierarchyFacePaletteProbability
public import SingletonTransfer.Regularity.BalancedProfileMarginals

/-!
# Actual coface density loss for the hierarchy face palette

Global profile balance gives the same local balance. The original edge
count and the actual irregular-assignment mass therefore control the
uniform probability of an allowed complete proper-face profile.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {r : ℕ} {a : ℕ → ℕ}

theorem hierarchyFacePalette_density_loss
    (P : Labeling V (r + 1) a) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j)
    (G : KGraph (r + 2) (Sigma V)) (Q : ℕ) (ε dmin : ℝ)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hdmin : 0 ≤ dmin)
    (hbalance : BalancedProfiles P σ) (e : Face (r + 2) I) :
    ((hostRelation G e.val).card : ℝ) / Fintype.card (LocalVertices V e.val) ≤
      (hierarchyFacePalette P G Q ε dmin).edgeProbability
        (fun J => uniformWeight (faceAlphabet r a J)) e + σ + dmin +
      (1 + σ) * ProfileMass.fraction
        (Finset.univ.filter fun p => ¬ faceLocalRegular P G Q ε e p) := by
  have hfiber (p : Profile e.val (r + 1) a) :
      ProfileMass.fiber (ofAssignment (P.restrict e.val)) Finset.univ p =
        fiber (P.restrict e.val) p := by
    ext x
    simp only [ProfileMass.mem_fiber, Finset.mem_univ, true_and, mem_fiber]
  have hupper (p : Profile e.val (r + 1) a) :
      ((ProfileMass.fiber (ofAssignment (P.restrict e.val)) Finset.univ p).card : ℝ) ≤
        (1 + σ) * ((Finset.univ : Finset (LocalVertices V e.val)).card : ℝ) /
          Fintype.card (Profile e.val (r + 1) a) := by
    rw [hfiber]
    have h := ((hbalance.restrict ha e.val).bounds p).2
    simp only [Fintype.card_eq_nat_card] at h
    simpa only [Finset.card_univ, Fintype.card_eq_nat_card, mul_div_assoc] using h
  have h := ProfileMass.density_le_retained_fraction (ofAssignment (P.restrict e.val))
    Finset.univ_nonempty (Finset.subset_univ (hostRelation G e.val))
    (faceLocalRegular P G Q ε e) hσ0 hdmin hupper
  rw [hierarchyFacePalette_edgeProbability_eq_retained P ha1 ha]
  simpa only [Finset.card_univ] using h

theorem hierarchyFacePalette_edgeProbability_lower
    (P : Labeling V (r + 1) a) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j)
    (G : KGraph (r + 2) (Sigma V)) (Q : ℕ) (ε dmin : ℝ)
    {σ η D : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < 1) (hdmin : 0 ≤ dmin)
    (hbalance : BalancedProfiles P σ) (e : Face (r + 2) I)
    (hdense : D * Fintype.card (LocalVertices V e.val) ≤
      ((hostRelation G e.val).card : ℝ))
    (hbad : ((Finset.univ.filter fun x : LocalVertices V e.val =>
      ¬ faceLocalRegular P G Q ε e (ofAssignment (P.restrict e.val) x)).card : ℝ) ≤
      η * Fintype.card (LocalVertices V e.val)) :
    D - (σ + dmin + (1 + σ) * (η / (1 - σ))) ≤
      (hierarchyFacePalette P G Q ε dmin).edgeProbability
        (fun J => uniformWeight (faceAlphabet r a J)) e := by
  let f := ofAssignment (P.restrict e.val)
  let Ω : Finset (LocalVertices V e.val) := Finset.univ
  let regular := faceLocalRegular P G Q ε e
  let B := Finset.univ.filter fun p : Profile e.val (r + 1) a => ¬ regular p
  have hfiber (p : Profile e.val (r + 1) a) :
      ProfileMass.fiber f Ω p = fiber (P.restrict e.val) p := by
    ext x
    simp only [f, Ω, ProfileMass.mem_fiber, Finset.mem_univ, true_and, mem_fiber]
  have hbounds (p : Profile e.val (r + 1) a) := (hbalance.restrict ha e.val).bounds p
  simp only [Fintype.card_eq_nat_card] at hbounds
  have hlower (p : Profile e.val (r + 1) a) :
      (1 - σ) * (Ω.card : ℝ) / Fintype.card (Profile e.val (r + 1) a) ≤
        (ProfileMass.fiber f Ω p).card := by
    rw [hfiber]
    simpa only [Ω, Finset.card_univ, Fintype.card_eq_nat_card, mul_div_assoc] using (hbounds p).1
  have hupper (p : Profile e.val (r + 1) a) :
      ((ProfileMass.fiber f Ω p).card : ℝ) ≤
        (1 + σ) * (Ω.card : ℝ) / Fintype.card (Profile e.val (r + 1) a) := by
    rw [hfiber]
    simpa only [Ω, Finset.card_univ, Fintype.card_eq_nat_card, mul_div_assoc] using (hbounds p).2
  have hmass : ((ProfileMass.preimage f Ω B).card : ℝ) ≤ η * Ω.card := by
    simpa only [ProfileMass.preimage, f, Ω, B, regular, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.card_univ] using hbad
  have hb := ProfileMass.fraction_le_of_mass_bound f Ω B Finset.univ_nonempty hσ hlower hmass
  have hret := ProfileMass.density_le_retained_fraction f Finset.univ_nonempty
    (Finset.subset_univ (hostRelation G e.val)) regular hσ0 hdmin hupper
  have hN : (0 : ℝ) < Fintype.card (LocalVertices V e.val) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hD := (le_div_iff₀ hN).mpr hdense
  have hscale := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1 + σ)
  rw [hierarchyFacePalette_edgeProbability_eq_retained P ha1 ha]
  change D - (σ + dmin + (1 + σ) * (η / (1 - σ))) ≤
    ProfileMass.fraction (ProfileMass.retainedProfiles f Ω (hostRelation G e.val) regular dmin)
  change _ ≤ _ + σ + dmin + (1 + σ) * ProfileMass.fraction B at hret
  simp only [Finset.card_univ] at hret
  linarith

end SingletonTransfer.Regularity.ComplexPartition
