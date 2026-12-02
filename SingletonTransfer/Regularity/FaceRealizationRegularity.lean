module

public import SingletonTransfer.Regularity.FaceRealizationRelations

/-!
# Genuine lower and top regularity for finite palette realizations

Every edge uses its certified original polyad. Local profile consistency
identifies all shared lower relations, while local injectivity of the type
map transports the actual face tests without changing any parameter.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices FacePartition

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [DecidableEq (Sigma V)] {r : ℕ} {a : ℕ → ℕ}
  {J : Type w} [LinearOrder J]

theorem faceRealizationRelations_lower_regular [∀ i, Nonempty (V i)]
    (P : Labeling V (r + 1) a) (ha1 : a 1 = 1)
    (G : KGraph (r + 2) (Sigma V)) (τ : J → I)
    (labels : Finset J → FacePalette.Profile (faceAlphabet (I := I) r a))
    {η : ℝ} (hη : 0 < η) (hreg : RegularCells P (fun _ => 1) (fun _ => η))
    (hfull : ∀ p : Profile I (r + 1) a, (fiber P p).Nonempty)
    {E Y : Finset J} (hτ : Set.InjOn τ (↑E : Set J)) (hYE : Y ⊆ E)
    {p : FacePalette.Profile (faceAlphabet (I := I) r a)}
    (hp : FacePalette.HasFaceProfile τ labels E p)
    (hY : 0 < Y.card) (hYr : Y.card < r + 2) :
    RegularOn (faceRealizationRelations P ha1 G τ labels Y)
      (lowerDomain (faceRealizationRelations P ha1 G τ labels) Y)
      (FaceTest 1 (⟨Y, rfl⟩ : Face Y.card J)) ((a Y.card : ℝ)⁻¹) η := by
  let R := withTopRelations (r + 2) (relation P (ofFaceProfile ha1 p))
    (fun X => relation P (ofFaceProfile ha1 p) X ∩ hostRelation G X)
  have hcard : (Y.image τ).card = Y.card := Finset.card_image_of_injOn (hτ.mono hYE)
  have hlow : RegularOn (R (Y.image τ)) (lowerDomain R (Y.image τ))
      (FaceTest 1 (⟨Y.image τ, rfl⟩ : Face (Y.image τ).card I))
      ((a Y.card : ℝ)⁻¹) η := by
    dsimp only [R]
    rw [lowerDomain_withTopRelations _ _ _ _ (by omega),
      withTopRelations, ite_eq_right (by omega : (Y.image τ).card ≠ r + 2)]
    by_cases hY1 : Y.card = 1
    · simpa only [hY1, ha1, Nat.cast_one, inv_one] using
        regularOn_singleton_relation P (ofFaceProfile ha1 p) ha1 (Y.image τ)
          (hcard.trans hY1) (FaceTest 1 (⟨Y.image τ, rfl⟩ : Face (Y.image τ).card I)) hη
    · have hΩ := lowerDomain_nonempty_of_fiber_nonempty P (ofFaceProfile ha1 p)
        (Y.image τ) (by omega) (hfull _)
      have h := (regularCells_iff_faceTest P (fun _ => 1) (fun _ => η)).mp hreg
        (ofFaceProfile ha1 p) (Y.image τ) (by omega) (by omega) hΩ
      simpa only [hcard] using h
  have h := regularOn_pullbackRelations τ R Y (hτ.mono hYE) hY hlow
  rw [← faceRealizationRelations_eq_pullback P ha1 G τ labels hτ hYE hp,
    ← lowerDomain_faceRealizationRelations_eq_pullback P ha1 G τ labels hτ hYE hp] at h
  exact h

theorem faceRealizationRelations_top_regular
    (P : Labeling V (r + 1) a) (ha1 : a 1 = 1)
    (G : KGraph (r + 2) (Sigma V)) (Q : ℕ) (ε dmin : ℝ)
    (τ : J → I) (labels : Finset J → FacePalette.Profile (faceAlphabet (I := I) r a))
    {E : Finset J}
    (hE : (hierarchyFacePalette P G Q ε dmin).RealizationAllows τ labels E) :
    let R := faceRealizationRelations P ha1 G τ labels
    relativeDensity (R E) (lowerDomain R E) ∈ Set.Icc dmin 1 ∧
    RegularOn (R E) (lowerDomain R E)
      (FaceTest Q (⟨E, rfl⟩ : Face E.card J))
      (relativeDensity (R E) (lowerDomain R E)) ε := by
  have hτ := RealizationAllows.injOn_type hE
  obtain ⟨hcardE, p, hp, hprofile⟩ := hE
  have hcard : (E.image τ).card = r + 2 := by
    rw [Finset.card_image_of_injOn hτ, hcardE]
  let e : Face (r + 2) I := ⟨E.image τ, hcard⟩
  have hselected := (mem_hierarchyFacePalette_restrict P ha1 G Q ε dmin e p).mp
    (((hierarchyFacePalette P G Q ε dmin).mem_graphOfProfile p e).mp hp)
  let p' := ofFaceProfile ha1 p
  let R' := withTopRelations (r + 2) (relation P p')
    (fun X => relation P p' X ∩ hostRelation G X)
  have htop : R' (E.image τ) = relation P p' e.val ∩ hostRelation G e.val := by
    simp only [R', withTopRelations, ite_eq_left hcard, e]
  have hboundary : lowerDomain R' (E.image τ) = relation P p' e.val := by
    rw [lowerDomain_withTopRelations _ _ _ _ hcard.le,
      lowerDomain_eq_relation_of_rank_lt P p' _ (by omega)]
  have hdensity : relativeDensity
      (faceRealizationRelations P ha1 G τ labels E)
      (lowerDomain (faceRealizationRelations P ha1 G τ labels) E) =
      relativeDensity (relation P p' e.val ∩ hostRelation G e.val)
        (relation P p' e.val) := by
    rw [faceRealizationRelations_eq_pullback P ha1 G τ labels hτ (Finset.Subset.refl _) hprofile,
      lowerDomain_faceRealizationRelations_eq_pullback P ha1 G τ labels hτ
        (Finset.Subset.refl _) hprofile,
      lowerDomain_pullbackRelations τ R' E hτ]
    change relativeDensity ((R' (E.image τ)).image (pullEquiv τ E hτ))
      ((lowerDomain R' (E.image τ)).image (pullEquiv τ E hτ)) = _
    rw [relativeDensity_image_equiv, htop, hboundary]
  refine ⟨⟨hdensity ▸ hselected.2.2, relativeDensity_le_one _ _⟩, ?_⟩
  have htarget : RegularOn (R' (E.image τ)) (lowerDomain R' (E.image τ))
      (FaceTest Q (⟨E.image τ, rfl⟩ : Face (E.image τ).card I))
      (relativeDensity (relation P p' e.val ∩ hostRelation G e.val)
        (relation P p' e.val)) ε := by
    rw [htop, hboundary]
    exact hselected.2.1.mono_tests
      (fun B hB => (faceTest_mk_iff_of_card_eq (E.image τ) hcard B).mp hB)
  have h := regularOn_pullbackRelations τ R' E hτ (by omega) htarget
  rw [← faceRealizationRelations_eq_pullback P ha1 G τ labels hτ (Finset.Subset.refl _) hprofile,
    ← lowerDomain_faceRealizationRelations_eq_pullback P ha1 G τ labels hτ
      (Finset.Subset.refl _) hprofile, ← hdensity] at h
  exact h

end SingletonTransfer.Regularity.ComplexPartition
