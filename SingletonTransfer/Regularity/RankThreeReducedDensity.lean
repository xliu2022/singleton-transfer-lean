module

public import SingletonTransfer.Regularity.RankTwoReducedPartition
public import SingletonTransfer.Regularity.RankThreeOriginalSourceRegularity
public import SingletonTransfer.Regularity.Cleaning
public import SingletonTransfer.Reduced.Restriction

/-!
# Actual dense reduced graphs from successful rank-three source repair

Original-source irregular assignments are first counted by actual edit
stability, then cleaned on a genuine set of cluster indices. The reduced
graph keeps every pair-label class and only the regular dense original
source polyads. Its density loss is explicit, and the cleaning budget
does not depend on the final pair alphabet.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {a : ℕ → ℕ} {c q n : ℕ}

omit [∀ i, Nonempty (V i)] in
/-- The actual irregular mass for one source colour is bounded by the
common all-colour exceptional assignment set. -/
theorem pairFacePartition_irregularMass_le
    (P : Labeling V 2 a) (ha1 : a 1 = 1) (ha2 : 0 < a 2)
    (hsurj : ∀ e : Face 2 I, Function.Surjective (P.topLabel e))
    (f : ∀ e : Face 3 I, LocalVertices V e.val → Fin c)
    (j : Fin c) (ε : ℝ) (e : Face 3 I) :
    (P.pairFacePartition ha2 hsurj).irregularMass e Finset.univ
      ((P.pairFacePartition ha2 hsurj).PolyadRegular e Finset.univ
        (labelCell (f e) j) (fun _ => FaceTest q e) ε) ≤
      (irregularColourAssignments (ofAssignment (P.restrict e.val)) (f e)
        (FaceTest q e) ε).card := by
  let B := P.pairFacePartition ha2 hsurj
  rw [FacePartition.irregularMass_eq_card]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_univ _, ?_⟩
  apply (mem_irregularAssignments _ _ _ _ x).mpr
  intro hreg
  apply (Finset.mem_filter.mp hx).2
  change RegularOn (labelCell (f e) j) (B.cellEdges e Finset.univ (B.profile e x))
    (FaceTest q e) (relativeDensity (labelCell (f e) j)
      (B.cellEdges e Finset.univ (B.profile e x))) ε
  have hcell : B.cellEdges e Finset.univ (B.profile e x) =
      labelCell (ofAssignment (P.restrict e.val)) (ofAssignment (P.restrict e.val) x) := by
    change B.cell e (B.profile e x) = _
    rw [pairFacePartition_cell_eq_fiber P ha1 ha2 hsurj,
      local_labelCell_eq_fiber]
  simpa only [hcell] using hreg

/-- One actual constituent loses only its low-density cells, original
irregular mass, host density error, and relative volume imbalance. -/
theorem BalancedProfiles.pairFacePartition_regularReduced_constituent
    (P : Labeling V 2 a) (ha1 : a 1 = 1) (ha2 : 0 < a 2)
    (hsurj : ∀ e : Face 2 I, Function.Surjective (P.topLabel e))
    (f : ∀ e : Face 3 I, LocalVertices V e.val → Fin c) (j : Fin c)
    {σ ε τ d κ β : ℝ} (hb : BalancedProfiles P σ) (hσ : 0 ≤ σ)
    (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    (hτ : 0 ≤ τ) (hdτ : τ ≤ d) (e : Face 3 I)
    (hdense : d * (n : ℝ) ^ 3 - κ * (n : ℝ) ^ 3 ≤ (labelCell (f e) j).card)
    (hbad : ((irregularColourAssignments (ofAssignment (P.restrict e.val)) (f e)
      (FaceTest q e) ε).card : ℝ) ≤ β * (n : ℝ) ^ 3) :
    ((d - τ - κ - β) / (1 + σ)) *
        (Fintype.card ((P.pairFacePartition ha2 hsurj).Profile e) : ℝ) ≤
      (((P.pairFacePartition ha2 hsurj).regularReduced
        (fun _ => Finset.univ) (fun X => labelCell (f X) j)
        (fun X _ => FaceTest q X) ε τ).tuples e).card := by
  let B := P.pairFacePartition ha2 hsurj
  let volume : ℝ := (n : ℝ) ^ 3 / (a 2 : ℝ) ^ 3
  have hvolume : 0 < volume := div_pos
    (pow_pos (Nat.cast_pos.mpr hn) _) (pow_pos (Nat.cast_pos.mpr ha2) _)
  have htotal : volume * (Fintype.card (B.Profile e) : ℝ) = (n : ℝ) ^ 3 := by
    rw [pairFacePartition_profile_card P ha2 hsurj e, Nat.cast_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha2)))
  have hambient : ((Finset.univ : Finset (LocalVertices V e.val)).card : ℝ) =
      (n : ℝ) ^ 3 := by
    rw [Finset.card_univ, LocalVertices.card_eq_pow hsize, e.property, Nat.cast_pow]
  have hmass := pairFacePartition_irregularMass_le (q := q) P ha1 ha2 hsurj f j ε e
  have h := B.denseProfiles_card_of_balanced e (Finset.subset_univ (labelCell (f e) j))
    (B.PolyadRegular e Finset.univ (labelCell (f e) j) (fun _ => FaceTest q e) ε)
    (B := volume) (ξ := 0) (η := σ) (β := β) (γ := κ)
    (err := κ * (n : ℝ) ^ 3) hτ hdτ hvolume (by linarith)
    (fun p => by
      change (B.cell e p).card ≤ (1 + σ) * volume
      exact (hb.pairFacePartition_cell_bounds P ha1 ha2 hsurj hsize e p).2)
    (by rw [sub_zero, one_mul, htotal, hambient])
    (by rwa [hambient])
    (by rw [mul_assoc, htotal])
    (by rw [mul_assoc, htotal]; exact hmass.trans hbad)
  simpa only [sub_zero, mul_one, FacePartition.regularReduced,
    FacePartition.toReduced, B] using h

/-- A successful actual source repair supplies a prescribed number of
indices with small original irregular mass on every retained triple.
The clean budget is independent of all hierarchy alphabets. -/
theorem RankThreeSourceSuccess.exists_original_mass_subset
    (P : Labeling V 2 a)
    (f : ∀ e : Face 3 I, LocalVertices V e.val → Fin c)
    {γ ν ε θ β : ℝ} {m : ℕ} (hs : RankThreeSourceSuccess P f q γ ν n)
    (hn : 0 < n) (hγε : γ ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hbudget : γ + θ + θ / ε ≤ ε)
    (hm : 3 ≤ m) (hmI : m ≤ Fintype.card I)
    (hclean : (m.choose 3 : ℝ) * (ν / θ) < β) :
    ∃ S : Finset I, S.card = m ∧ ∀ e : Face 3 I, e.val ⊆ S →
      ((irregularColourAssignments (ofAssignment (P.restrict e.val)) (f e)
        (FaceTest q e) ε).card : ℝ) < β * (n : ℝ) ^ 3 := by
  let bad (e : Face 3 I) : ℝ :=
    (irregularColourAssignments (ofAssignment (P.restrict e.val)) (f e)
      (FaceTest q e) ε).card
  have hN : 0 < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) _
  have hsum : (∑ e : Face 3 I, bad e / (n : ℝ) ^ 3) ≤
      (ν / θ) * ((Fintype.card I).choose 3 : ℝ) := by
    rw [← Finset.sum_div, div_le_iff₀ hN]
    simpa only [Face.card] using
      hs.total_original_irregularColourAssignments_le P f hγε hε hθ hbudget
  obtain ⟨S, hS, hgood⟩ := Cleaning.exists_subset_all_weights_lt_of_average
    (fun e => bad e / (n : ℝ) ^ 3)
    (fun _ => div_nonneg (Nat.cast_nonneg _) hN.le) hm hmI hsum hclean
  exact ⟨S, hS, fun e he => (div_lt_iff₀ hN).mp (hgood e he)⟩

/-- The actual source, actual balanced pair hierarchy and actual successful
repair produce a uniformly dense reduced graph on exactly `m` indices.
All pair labels are retained; only irregular or sparse tuples are deleted. -/
theorem RankThreeSourceSuccess.exists_original_regularReduced_restriction
    (P : Labeling V 2 a) (ha1 : a 1 = 1) (ha2 : 0 < a 2)
    (f : ∀ e : Face 3 I, LocalVertices V e.val → Fin c) (j : Fin c)
    {γ ν ε θ σ β τ d κ : ℝ} {m : ℕ} (hs : RankThreeSourceSuccess P f q γ ν n)
    (hb : BalancedProfiles P σ) (hσ0 : 0 ≤ σ) (hσ : σ < 1)
    (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    (hγε : γ ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hbudget : γ + θ + θ / ε ≤ ε) (hτ : 0 ≤ τ) (hdτ : τ ≤ d)
    (hm : 3 ≤ m) (hmI : m ≤ Fintype.card I)
    (hclean : (m.choose 3 : ℝ) * (ν / θ) < β)
    (hdense : ∀ e : Face 3 I,
      d * (n : ℝ) ^ 3 - κ * (n : ℝ) ^ 3 ≤ (labelCell (f e) j).card) :
    ∃ ι : Fin m ↪o I,
      (((P.pairFacePartition ha2 (hb.topLabel_surjective hσ)).regularReduced
        (fun _ => Finset.univ) (fun X => labelCell (f X) j)
        (fun X _ => FaceTest q X) ε τ).restrict ι).UniformDense
          ((d - τ - κ - β) / (1 + σ)) := by
  obtain ⟨S, hS, hgood⟩ := hs.exists_original_mass_subset P f hn hγε hε hθ
    hbudget hm hmI hclean
  let ι : Fin m ↪o I := S.orderEmbOfFin hS
  let B := P.pairFacePartition ha2 (hb.topLabel_surjective hσ)
  let A := B.regularReduced (fun _ => Finset.univ) (fun X => labelCell (f X) j)
    (fun X _ => FaceTest q X) ε τ
  refine ⟨ι, ?_⟩
  intro e
  have hsubset : (Face.map ι.toEmbedding e).val ⊆ S := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact S.orderEmbOfFin_mem hS y
  have hbound := hb.pairFacePartition_regularReduced_constituent P ha1 ha2
    (hb.topLabel_surjective hσ) f j hσ0 hn hsize hτ hdτ (Face.map ι.toEmbedding e)
    (hdense _) (hgood _ hsubset).le
  rw [pairFacePartition_profile_card P ha2 (hb.topLabel_surjective hσ),
    Nat.cast_pow] at hbound
  change ((d - τ - κ - β) / (1 + σ)) *
      (∏ _i : Fin 3, (a 2 : ℝ)) ≤ ((A.restrict ι).tuples e).card
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ReducedGraph.restrict_tuples_card]
  exact hbound

end SingletonTransfer.Regularity.ComplexPartition
