module

public import SingletonTransfer.Regularity.TrivialPartition
public import SingletonTransfer.Regularity.FaceRegularity
public import SingletonTransfer.Regularity.SimultaneousFaceRegularity

/-!
# A uniform bound for simultaneous top-face regularity

Starting from one cell on every face gives an actual face partition with
small irregular mass on every constituent. The number of labels is chosen
before the finite nonempty clusters and their host-edge relations. This is
a top-face regularity statement on fixed clusters; lower layers of a regular
complex are not asserted by this construction.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

universe v

attribute [local instance] Classical.propDecidable

/-- For fixed uniformity, cluster count, number of tests and error, there is
a label bound that works for all finite nonempty clusters and all actual
constituent edge sets simultaneously. -/
theorem exists_face_regularity_bound (k m q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (E : ∀ e : Face k (Fin m), Finset (LocalVertices V e.val)),
        ∃ P : FacePartition k (Fin m) V,
          (∀ X, P.size X ≤ t) ∧ ∀ e, P.badMass e (E e) q δ < δ := by
  obtain ⟨L, hL⟩ := exists_nat_gt ((m.choose k : ℝ) / δ ^ 4)
  have hL' : (m.choose k : ℝ) < δ ^ 4 * (L : ℝ) := by
    have h := (div_lt_iff₀ (pow_pos hδ 4)).mp hL
    simpa only [mul_comm] using h
  refine ⟨faceRefinementBound k q 1 L,
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_faceRefinementBound k q 1 L), ?_⟩
  intro V _ _ E
  obtain ⟨P, _hP, hsize, hgood⟩ :=
    (trivial k (Fin m) V).exists_bounded_simultaneous_face_regularity E q hδ
      (t := 1) (by intro X; exact le_rfl) L (by
        simpa only [Face.card, Fintype.card_fin] using hL')
  exact ⟨P, hsize, hgood⟩

/-- The simultaneous existence theorem in terms of actual numbers of
crossing assignments lying in irregular polyads. -/
theorem exists_face_regularity_bound_counts (k m q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (E : ∀ e : Face k (Fin m), Finset (LocalVertices V e.val)),
        ∃ P : FacePartition k (Fin m) V,
          (∀ X, P.size X ≤ t) ∧ ∀ e,
            P.irregularMass e Finset.univ
              (fun p => RegularOn (E e) (P.cell e p) (FaceTest q e)
                (relativeDensity (E e) (P.cell e p)) δ) <
              δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
  obtain ⟨t, ht, h⟩ := exists_face_regularity_bound.{v} k m q hδ
  refine ⟨t, ht, ?_⟩
  intro V _ _ E
  obtain ⟨P, hsize, hgood⟩ := h V E
  refine ⟨P, hsize, ?_⟩
  intro e
  -- The generic counting lemma uses classical equality on its index type.
  -- Identify the two finite enumerations before transporting their counts.
  let F : Fintype (LocalVertices V e.val) := inferInstance
  let F' : Fintype (LocalVertices V e.val) := by
    clear F
    letI : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a = b)
    exact inferInstance
  have hF : F = F' := Subsingleton.elim _ _
  change P.irregularMass e (@Finset.univ _ F)
    (fun p => RegularOn (E e) (P.cell e p) (FaceTest q e)
      (relativeDensity (E e) (P.cell e p)) δ) <
    δ * (@Fintype.card (LocalVertices V e.val) F : ℝ)
  rw [hF]
  exact (P.badMass_lt_iff_irregularMass_lt e (E e) q δ).mp (hgood e)

end SingletonTransfer.Regularity.FacePartition
