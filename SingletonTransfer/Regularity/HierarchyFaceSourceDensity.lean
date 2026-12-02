module

public import SingletonTransfer.Regularity.HierarchyFacePaletteDensity
public import SingletonTransfer.Regularity.RankOriginalProfileCleaning
public import SingletonTransfer.Regularity.OriginalHostProfileDensity

/-!
# Face-palette density with the original source's bad-profile charge

Balanced local fibers are nonempty. A profile that is regular for every
original source color is therefore a regular nonempty edge polyad. The
palette loss is charged directly to the already controlled source-profile
fraction, with no conversion back through assignment mass.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {r c : ℕ} {a : ℕ → ℕ}

theorem bad_faceLocalRegular_subset_sourceIrregularProfiles
    (P : Labeling V (r + 1) a)
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j)
    (G : KGraph (r + 2) (Sigma V))
    (f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin c)
    (j : Fin c) (Q : ℕ) (ε : ℝ) {σ : ℝ} (hσ : σ < 1)
    (hbalance : BalancedProfiles P σ) (e : Face (r + 2) I)
    (hsource : labelCell (f e) j = hostRelation G e.val) :
    (Finset.univ.filter fun p => ¬ faceLocalRegular P G Q ε e p) ⊆
      sourceIrregularProfiles P f Q ε e := by
  intro p hp
  have hpnot := (Finset.mem_filter.mp hp).2
  by_contra hbad
  have hreg : RegularOn (labelCell (f e) j)
      (labelCell (ofAssignment (P.restrict e.val)) p) (FaceTest Q e)
      (relativeDensity (labelCell (f e) j)
        (labelCell (ofAssignment (P.restrict e.val)) p)) ε := by
    by_contra hn
    exact hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hn⟩)
  rw [local_labelCell_eq_fiber] at hreg
  have hreg' := (regularOn_filter_colour_iff (f e) j
    (fiber (P.restrict e.val) p) (FaceTest Q e) ε).mpr hreg
  have hfilter : (fiber (P.restrict e.val) p).filter (fun x => f e x = j) =
      fiber (P.restrict e.val) p ∩ hostRelation G e.val := by
    rw [← hsource]
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, mem_labelCell]
  rw [hfilter] at hreg'
  exact hpnot ⟨(hbalance.restrict ha e.val).fiber_nonempty hσ p, hreg'⟩

theorem hierarchyFacePalette_density_loss_source
    (P : Labeling V (r + 1) a) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j)
    (G : KGraph (r + 2) (Sigma V))
    (f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin c)
    (j : Fin c) (Q : ℕ) (ε dmin : ℝ) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : σ < 1) (hdmin : 0 ≤ dmin)
    (hbalance : BalancedProfiles P σ) (e : Face (r + 2) I)
    (hsource : labelCell (f e) j = hostRelation G e.val) :
    ((hostRelation G e.val).card : ℝ) / Fintype.card (LocalVertices V e.val) ≤
      (hierarchyFacePalette P G Q ε dmin).edgeProbability
        (fun J => uniformWeight (faceAlphabet r a J)) e + σ + dmin +
      (1 + σ) * ProfileMass.fraction (sourceIrregularProfiles P f Q ε e) := by
  have h := hierarchyFacePalette_density_loss P ha1 ha G Q ε dmin hσ0 hdmin hbalance e
  have hsub := bad_faceLocalRegular_subset_sourceIrregularProfiles
    P ha G f j Q ε hσ hbalance e hsource
  have hfrac : ProfileMass.fraction (Finset.univ.filter fun p => ¬ faceLocalRegular P G Q ε e p) ≤
      ProfileMass.fraction (sourceIrregularProfiles P f Q ε e) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hfrac (by linarith : 0 ≤ (1 : ℝ) + σ)))

theorem originalHost_facePalette_density_loss
    {Host : Type w} [DecidableEq Host] (P : Labeling V (r + 1) a)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j)
    (G : KGraph (r + 2) Host) (embed : Sigma V ↪ Host)
    (Q : ℕ) (ε dmin : ℝ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < 1)
    (hdmin : 0 ≤ dmin) (hbalance : BalancedProfiles P σ) (e : Face (r + 2) I) :
    ((hostRelation (G.clone embed) e.val).card : ℝ) /
        Fintype.card (LocalVertices V e.val) ≤
      (hierarchyFacePalette P (G.clone embed) Q ε dmin).edgeProbability
        (fun J => uniformWeight (faceAlphabet r a J)) e + σ + dmin +
      (1 + σ) * ProfileMass.fraction
        (sourceIrregularProfiles P
          (fun _e x => OriginalHost.edgeColour G ((toEdge x).image embed)) Q ε e) := by
  apply hierarchyFacePalette_density_loss_source P ha1 ha (G.clone embed)
    (fun _e x => OriginalHost.edgeColour G ((toEdge x).image embed)) (1 : Fin 2)
    Q ε dmin hσ0 hσ hdmin hbalance e
  ext x
  simp only [mem_labelCell, OriginalHost.edgeColour_eq_one, mem_hostRelation,
    KGraph.mem_clone, card_toEdge, e.property, true_and]

end SingletonTransfer.Regularity.ComplexPartition
