module

public import SingletonTransfer.Regularity.RegularitySlicing
public import SingletonTransfer.Regularity.BoundaryVolumes
public import SingletonTransfer.Regularity.ComplexRefinement

/-!
# Regularity on actual refined boundaries

An old relation keeps its regularity after restriction to a sufficiently
large new boundary, with the explicit loss given by the boundary's relative
volume. Global profile counting supplies that volume for a regular refined
hierarchy. The restricted relation is exactly the old own-label colour on
the new boundary; no exact equitability of that colour is asserted.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

section FiniteSets

variable {X : Type u} [DecidableEq X]

/-- Restricting the source to its ambient set changes none of its tests. -/
theorem regularOn_inter_ambient_iff {E Ω : Finset X}
    {test : Finset X → Prop} {d δ : ℝ} :
    RegularOn (E ∩ Ω) Ω test d δ ↔ RegularOn E Ω test d δ := by
  constructor <;> intro h B hB hBΩ hlarge
  · have ht := h B hB hBΩ hlarge
    simpa only [relativeDensity, Finset.inter_assoc,
      Finset.inter_eq_right.mpr hBΩ] using ht
  · simpa only [relativeDensity, Finset.inter_assoc,
      Finset.inter_eq_right.mpr hBΩ] using h B hB hBΩ hlarge

/-- Global relative volume is a sufficient slicing ratio for every old ambient. -/
theorem RegularOn.slice_of_card_univ [Fintype X]
    {E Ω Ω' : Finset X} {test : Finset X → Prop} {d δ ρ : ℝ}
    (h : RegularOn E Ω test d δ) (hsub : Ω' ⊆ Ω)
    (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hvolume : ρ * (Fintype.card X : ℝ) ≤ Ω'.card) :
    RegularOn (E ∩ Ω') Ω' test d (δ / ρ) := by
  have hcard : (Ω.card : ℝ) ≤ Fintype.card X := by
    exact_mod_cast Finset.card_le_univ Ω
  have hsize : ρ * (Ω.card : ℝ) ≤ Ω'.card :=
    (mul_le_mul_of_nonneg_left hcard hρ.le).trans hvolume
  exact regularOn_inter_ambient_iff.mpr (h.slice hsub hδ hρ hρ1 hsize)

/-- Testing the new boundary controls its density without the slicing loss. -/
theorem RegularOn.slice_density_le_of_card_univ [Fintype X]
    {E Ω Ω' : Finset X} {test : Finset X → Prop} {d δ ρ : ℝ}
    (h : RegularOn E Ω test d δ) (hsub : Ω' ⊆ Ω)
    (hρ : 0 ≤ ρ) (hvolume : ρ * (Fintype.card X : ℝ) ≤ Ω'.card)
    (htest : test Ω') (hδρ : δ ≤ ρ) :
    |relativeDensity E Ω' - d| ≤ δ := by
  have hcard : (Ω.card : ℝ) ≤ Fintype.card X := by
    exact_mod_cast Finset.card_le_univ Ω
  exact h.slice_density_le hsub
    ((mul_le_mul_of_nonneg_left hcard hρ).trans hvolume) htest hδρ

end FiniteSets

/-- A boundary/colour fibre is the actual intersection of its two fibres. -/
theorem labelCell_pair_eq_inter_cells {X : Type u} {B : Type v} {C : Type w}
    [Fintype X] [DecidableEq X] (b : X → B) (f : X → C) (p : B) (c : C) :
    labelCell (fun x => (b x, f x)) (p, c) = labelCell f c ∩ labelCell b p := by
  ext x
  simp only [mem_labelCell, Prod.mk.injEq, Finset.mem_inter]
  exact and_comm

namespace ComplexPartition

open PartiteComplex

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {s : ℕ} {a b : ℕ → ℕ}

/-- Every actual coherent lower boundary is itself an allowed positive face test. -/
theorem lowerDomain_isFaceTest (P : Labeling V s a) (p : Profile I s a)
    {k t : ℕ} (e : Face k I) (hk : 2 ≤ k) (ht : 0 < t) :
    FacePartition.FaceTest t e (lowerDomain (relation P p) e.val) := by
  rcases e with ⟨X, hX⟩
  subst k
  apply FacePartition.FaceTest.of_one (hq := ht)
  apply (FacePartition.faceTest_one_iff_cliqueDomain (by omega) ⟨X, rfl⟩ _).mpr
  refine ⟨fun Z => relation P p Z.val, ?_⟩
  exact (lowerDomain_eq_cliqueDomain (relation P p) (relation_coherent P p) X hk).symm

omit [LinearOrder I] in
/-- On a new boundary, an old coherent cell is exactly its old own-label colour. -/
theorem relation_inter_refined_lowerDomain_eq_filter
    {P : Labeling V s a} {Q : Labeling V s b} (hQP : Q.Refines P)
    (p : Set.range (ofAssignment Q)) (X : ↥(completeFaces (I := I) s)) :
    relation P (hQP.coarseProfile p) X.val ∩ lowerDomain (relation Q p.val) X.val =
      (lowerDomain (relation Q p.val) X.val).filter
        (fun x => P.label X x = hQP.coarseProfile p X) := by
  rw [relation_eq_filter_lowerDomain]
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, hc⟩, hx⟩
    exact ⟨hx, hc⟩
  · rintro ⟨hx, hc⟩
    exact ⟨⟨hQP.lowerDomain_subset p X.val hx, hc⟩, hx⟩

omit [LinearOrder I] in
/-- The same exact restriction identity holds for every old own-label colour. -/
theorem relation_update_inter_refined_lowerDomain_eq_filter
    {P : Labeling V s a} {Q : Labeling V s b} (hQP : Q.Refines P)
    (p : Set.range (ofAssignment Q)) (X : ↥(completeFaces (I := I) s))
    (c : Fin (a X.val.card)) :
    relation P (Function.update (hQP.coarseProfile p) X c) X.val ∩
        lowerDomain (relation Q p.val) X.val =
      (lowerDomain (relation Q p.val) X.val).filter (fun x => P.label X x = c) := by
  rw [relation_update_eq_filter]
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, hc⟩, hx⟩
    exact ⟨hx, hc⟩
  · rintro ⟨hx, hc⟩
    exact ⟨⟨hQP.lowerDomain_subset p X.val hx, hc⟩, hx⟩

variable [∀ i, Nonempty (V i)]

/-- Global profile counts supply the slicing ratio for any regular source
whose old ambient contains the specified new lower boundary. -/
theorem regularOn_counted_lowerDomain
    (Q : Labeling V s b)
    (q : Finset I → ℕ) (ε : ℕ → ℝ)
    (hb1 : b 1 = 1) (hb : ∀ j ∈ Finset.Icc 2 s, 0 < b j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hε : ∀ j ∈ Finset.Icc 2 s, 0 ≤ ε j) (hQ : RegularCells Q q ε)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * ε j) ≤
      σ / Fintype.card (Profile I s b))
    (p : Profile I s b) (X : Finset I)
    {E Ω : Finset (LocalVertices V X)} {test : Finset (LocalVertices V X) → Prop}
    {d δ : ℝ} (hδ : 0 ≤ δ) (hsub : lowerDomain (relation Q p) X ⊆ Ω)
    (hreg : RegularOn E Ω test d δ) :
    RegularOn (E ∩ lowerDomain (relation Q p) X)
      (lowerDomain (relation Q p) X) test
      d (δ / ((1 - σ) / Fintype.card (Profile I s b))) := by
  have hL : (0 : ℝ) < Fintype.card (Profile I s b) :=
    Nat.cast_pos.mpr (card_profile_pos I s b hb1 hb)
  have hL1 : (1 : ℝ) ≤ Fintype.card (Profile I s b) := by
    exact_mod_cast card_profile_pos I s b hb1 hb
  have hρ : 0 < (1 - σ) / Fintype.card (Profile I s b) :=
    div_pos (sub_pos.mpr hσ) hL
  have hρ1 : (1 - σ) / (Fintype.card (Profile I s b) : ℝ) ≤ 1 :=
    (div_le_one hL).mpr (by linarith)
  exact hreg.slice_of_card_univ hsub hδ hρ hρ1
    (lowerDomain_volume_of_regularCells Q q ε hb1 hb hq hε hQ hσ hbudget p X)

/-- Counted volumes of the refined hierarchy give an explicit old-colour
regularity bound on each actual new lower boundary. -/
theorem regularOn_refined_lowerDomain_of_regularCells
    {P : Labeling V s a} {Q : Labeling V s b} (hQP : Q.Refines P)
    (q : Finset I → ℕ) (ε : ℕ → ℝ)
    (hb1 : b 1 = 1) (hb : ∀ j ∈ Finset.Icc 2 s, 0 < b j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hε : ∀ j ∈ Finset.Icc 2 s, 0 ≤ ε j) (hQ : RegularCells Q q ε)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * ε j) ≤
      σ / Fintype.card (Profile I s b))
    (p : Set.range (ofAssignment Q)) (X : ↥(completeFaces (I := I) s))
    {t : ℕ} {d δ : ℝ} (hδ : 0 ≤ δ)
    (hreg : RegularOn (relation P (hQP.coarseProfile p) X.val)
      (lowerDomain (relation P (hQP.coarseProfile p)) X.val)
      (FacePartition.FaceTest t (⟨X.val, rfl⟩ : Face X.val.card I)) d δ) :
    RegularOn ((lowerDomain (relation Q p.val) X.val).filter
      (fun x => P.label X x = hQP.coarseProfile p X))
      (lowerDomain (relation Q p.val) X.val)
      (FacePartition.FaceTest t (⟨X.val, rfl⟩ : Face X.val.card I))
      d (δ / ((1 - σ) / Fintype.card (Profile I s b))) := by
  have ht := regularOn_counted_lowerDomain Q q ε hb1 hb hq hε hQ hσ0 hσ hbudget
    p.val X.val hδ (hQP.lowerDomain_subset p X.val) hreg
  rwa [relation_inter_refined_lowerDomain_eq_filter hQP p X] at ht

/-- Arbitrary old colours may be split above the same refined boundary.
Changing the old own-label does not change its coarse ambient domain. -/
theorem regularOn_refined_colour_of_regularCells
    {P : Labeling V s a} {Q : Labeling V s b} (hQP : Q.Refines P)
    (q : Finset I → ℕ) (ε : ℕ → ℝ)
    (hb1 : b 1 = 1) (hb : ∀ j ∈ Finset.Icc 2 s, 0 < b j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hε : ∀ j ∈ Finset.Icc 2 s, 0 ≤ ε j) (hQ : RegularCells Q q ε)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * ε j) ≤
      σ / Fintype.card (Profile I s b))
    (p : Set.range (ofAssignment Q)) (X : ↥(completeFaces (I := I) s))
    (c : Fin (a X.val.card)) {t : ℕ} {d δ : ℝ} (hδ : 0 ≤ δ)
    (hreg : RegularOn (relation P (Function.update (hQP.coarseProfile p) X c) X.val)
      (lowerDomain (relation P (Function.update (hQP.coarseProfile p) X c)) X.val)
      (FacePartition.FaceTest t (⟨X.val, rfl⟩ : Face X.val.card I)) d δ) :
    RegularOn ((lowerDomain (relation Q p.val) X.val).filter (fun x => P.label X x = c))
      (lowerDomain (relation Q p.val) X.val)
      (FacePartition.FaceTest t (⟨X.val, rfl⟩ : Face X.val.card I))
      d (δ / ((1 - σ) / Fintype.card (Profile I s b))) := by
  rw [lowerDomain_update] at hreg
  have ht := regularOn_counted_lowerDomain Q q ε hb1 hb hq hε hQ hσ0 hσ hbudget
    p.val X.val hδ (hQP.lowerDomain_subset p X.val) hreg
  rwa [relation_update_inter_refined_lowerDomain_eq_filter hQP p X c] at ht

end ComplexPartition
end SingletonTransfer.Regularity
