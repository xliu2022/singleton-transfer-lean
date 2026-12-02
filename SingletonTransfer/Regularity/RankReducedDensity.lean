module

public import SingletonTransfer.Regularity.RankReducedIrregularMass
public import SingletonTransfer.Regularity.TopFacePartitionVolumes
public import SingletonTransfer.Reduced.Restriction

/-!
# Dense reduced graphs over one fixed common lower profile

Every codimension-one class contains all actual hierarchy top labels.
An edge is retained precisely when its true cell over the common lower
profile is regular for the original source and has sufficient actual
source density. Real balance bounds and the actual cleaned bad-section
fraction give the displayed density loss on a genuine index restriction.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {a : ℕ → ℕ} {r c q n : ℕ}

/-- The actual original-source reduced graph over one coherent global
lower profile, with all independent top labels retained as face classes. -/
def Labeling.fixedBoundaryRegularReduced
    (P : Labeling V (r + 1) a) (hatop : 0 < a (r + 1))
    (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e))
    (p : Profile I r a)
    (f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin c)
    (j : Fin c) (q : ℕ) (ε τ : ℝ) : ReducedGraph (r + 2) I :=
  (P.topFacePartition hatop hsurj).regularReduced
    (fun e => relation (P.truncate (Nat.le_succ r)) p e.val)
    (fun e => relation (P.truncate (Nat.le_succ r)) p e.val ∩ labelCell (f e) j)
    (fun e _ => FaceTest q e) ε τ

variable [∀ i, Nonempty (V i)]

/-- One actual constituent has the explicit loss from cell imbalance,
low source density, host-test error and bad original-source sections. -/
theorem BalancedProfiles.fixedBoundaryRegularReduced_constituent
    (P : Labeling V (r + 1) a) (hatop : 0 < a (r + 1))
    (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e))
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j) (p : Profile I r a)
    (f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin c) (j : Fin c)
    {σ ε τ d κ β : ℝ} (hb : BalancedProfiles P σ) (hσ : 0 ≤ σ)
    (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    (hτ : 0 ≤ τ) (hdτ : τ ≤ d) (e : Face (r + 2) I)
    (hdense : d * ((relation (P.truncate (Nat.le_succ r)) p e.val).card : ℝ) -
      κ * topCellVolume r a n * Fintype.card ((P.topFacePartition hatop hsurj).Profile e) ≤
        (relation (P.truncate (Nat.le_succ r)) p e.val ∩ labelCell (f e) j).card)
    (hbad : ProfileMass.fraction
      (sourceIrregularTopSections P f q ε e (restrictProfile p e.val)) ≤ β) :
    (((d - τ) * (1 - σ) - κ - β * (1 + σ)) / (1 + σ)) *
        (Fintype.card ((P.topFacePartition hatop hsurj).Profile e) : ℝ) ≤
      ((P.fixedBoundaryRegularReduced hatop hsurj p f j q ε τ).tuples e).card := by
  let B := P.topFacePartition hatop hsurj
  let Ω := relation (P.truncate (Nat.le_succ r)) p e.val
  have hvolume : 0 < topCellVolume r a n := topCellVolume_pos r a hn ha
  have hupper := fun z => (hb.topFacePartition_cellEdges_bounds P hatop hsurj ha hsize p e z).2
  have hmass := topFacePartition_irregularMass_le_of_bad_sections (q := q)
    P hatop hsurj p f j ε e
    (show 0 ≤ (1 + σ) * topCellVolume r a n by positivity) hupper hbad
  have h := B.denseProfiles_card_of_balanced e
    (Finset.inter_subset_left : Ω ∩ labelCell (f e) j ⊆ Ω)
    (B.PolyadRegular e Ω (Ω ∩ labelCell (f e) j) (fun _ => FaceTest q e) ε)
    (B := topCellVolume r a n) (ξ := σ) (η := σ) (β := β * (1 + σ)) (γ := κ)
    (err := κ * topCellVolume r a n * Fintype.card (B.Profile e))
    hτ hdτ hvolume (by linarith) hupper
    (hb.topFacePartition_boundary_bounds P hatop hsurj ha hsize p e).1
    hdense le_rfl (by simpa only [mul_assoc] using hmass)
  simpa only [Labeling.fixedBoundaryRegularReduced, FacePartition.regularReduced,
    FacePartition.toReduced, B, Ω] using h

/-- Actual source success selects one global lower profile and exactly
the requested number of indices. The resulting restriction is uniformly
dense, with coherent shared top-label classes and the original source. -/
theorem RankSourceSuccess.exists_original_fixedBoundaryRegularReduced_restriction
    (P : Labeling V (r + 1) a)
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j)
    (f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin c) (j : Fin c)
    {γ ν ε θ σ β τ d κ : ℝ} {m : ℕ} (hs : RankSourceSuccess P f q γ ν n)
    (hb : BalancedProfiles P σ) (hσ0 : 0 ≤ σ) (hσ : σ < 1)
    (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    (hγε : γ ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hbudget : γ + θ + θ / ε ≤ ε) (hτ : 0 ≤ τ) (hdτ : τ ≤ d)
    (hm : r + 2 ≤ m) (hmI : m ≤ Fintype.card I)
    (hclean : (m.choose (r + 2) : ℝ) * (ν / (θ * (1 - σ))) < β)
    (hdense : ∀ (p : Profile I r a) (e : Face (r + 2) I),
      d * ((relation (P.truncate (Nat.le_succ r)) p e.val).card : ℝ) -
        κ * topCellVolume r a n * (a (r + 1) : ℝ) ^ (r + 2) ≤
          (relation (P.truncate (Nat.le_succ r)) p e.val ∩ labelCell (f e) j).card) :
    ∃ p : Profile I r a, ∃ ι : Fin m ↪o I,
      (((P.fixedBoundaryRegularReduced
        (ha (r + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
        (hb.topLabel_surjective hσ) p f j q ε τ).restrict ι).UniformDense
          (((d - τ) * (1 - σ) - κ - β * (1 + σ)) / (1 + σ))) := by
  obtain ⟨p, S, hS, hgood⟩ := hs.exists_original_regular_lower_profile_subset
    (r := r) (c := c) (q := q) (n := n) P f hb hσ ha hn hsize
    hγε hε hθ hbudget hm hmI hclean
  let ι : Fin m ↪o I := S.orderEmbOfFin hS
  have hatop : 0 < a (r + 1) := ha (r + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  let A := P.fixedBoundaryRegularReduced hatop (hb.topLabel_surjective hσ) p f j q ε τ
  refine ⟨p, ι, ?_⟩
  intro e
  have hsubset : (Face.map ι.toEmbedding e).val ⊆ S := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact S.orderEmbOfFin_mem hS y
  have hdense' :
      d * ((relation (P.truncate (Nat.le_succ r)) p (Face.map ι.toEmbedding e).val).card : ℝ) -
        κ * topCellVolume r a n *
          Fintype.card ((P.topFacePartition hatop (hb.topLabel_surjective hσ)).Profile
            (Face.map ι.toEmbedding e)) ≤
        (relation (P.truncate (Nat.le_succ r)) p (Face.map ι.toEmbedding e).val ∩
          labelCell (f (Face.map ι.toEmbedding e)) j).card := by
    simpa only [topFacePartition_profile_card, Nat.cast_pow] using hdense p (Face.map ι.toEmbedding e)
  have hbound := hb.fixedBoundaryRegularReduced_constituent P hatop
    (hb.topLabel_surjective hσ) ha p f j hσ0 hn hsize hτ hdτ
    (Face.map ι.toEmbedding e) hdense' (hgood _ hsubset).le
  rw [topFacePartition_profile_card, Nat.cast_pow] at hbound
  change (((d - τ) * (1 - σ) - κ - β * (1 + σ)) / (1 + σ)) *
    (∏ _i : Fin (r + 2), (a (r + 1) : ℝ)) ≤ ((A.restrict ι).tuples e).card
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ReducedGraph.restrict_tuples_card]
  exact hbound

end SingletonTransfer.Regularity.ComplexPartition
