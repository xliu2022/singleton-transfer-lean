module

public import SingletonTransfer.Regularity.ParentAssignmentCounts
public import SingletonTransfer.Regularity.ParentColourSource
public import SingletonTransfer.Regularity.ChangedSourceFamilyEnergy

/-!
# Actual source-edit transport through vertex refinement

The child source on a parent-crossing face reads the old source at the
actual embedded assignment. Joint vertex injectivity bounds the total
inherited edit count without a child-face multiplicity factor. An arbitrary
source on parent-colliding faces pays precisely their assignment volume.
All normalizations refer to actual vertex and assignment cardinalities.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators
open VertexRefinement

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v} [∀ i, Fintype (V i)]
  {C : Type t} {k : ℕ}

/-- Total actual changed assignments, before choosing a normalization. -/
def colourEditCount (f g : ∀ e : Face k I, LocalVertices V e.val → C) : ℕ :=
  ∑ e, (changedLabels (f e) (g e)).card

/-- A changed actual assignment lies in one of the two intermediate edit sets. -/
theorem colourEditCount_triangle
    (f g h : ∀ e : Face k I, LocalVertices V e.val → C) :
    colourEditCount f h ≤ colourEditCount f g + colourEditCount g h := by
  unfold colourEditCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx
  by_cases hfg : f e x = g e x
  · exact Finset.mem_union_right _ ((mem_changedLabels _ _ x).mpr
      (by simpa only [hfg] using (mem_changedLabels _ _ x).mp hx))
  · exact Finset.mem_union_left _ ((mem_changedLabels _ _ x).mpr hfg)

/-- Equal actual class sizes turn the family mass into one total count
divided by the actual common face volume. Empty classes are included. -/
theorem colourEditMass_eq_count_div_pow (n : ℕ)
    (hsize : ∀ i, Fintype.card (V i) = n)
    (f g : ∀ e : Face k I, LocalVertices V e.val → C) :
    colourEditMass f g = (colourEditCount f g : ℝ) / (n : ℝ) ^ k := by
  have hvol (e : Face k I) : Fintype.card (LocalVertices V e.val) = n ^ k := by
    rw [Fintype.card_pi]
    simp only [hsize, Finset.prod_const, Finset.card_univ, Fintype.card_coe, e.property]
  unfold colourEditMass colourEditCount
  simp only [hvol, Nat.cast_pow, Nat.cast_sum, Finset.sum_div]

variable {J : Type w} [Fintype J] [DecidableEq I]
  {W : J → Type z} [∀ j, Fintype (W j)]

/-- With the same collision default, only inherited old source changes
remain. Joint vertex injectivity prevents multiple charges across child faces. -/
theorem colourEditCount_parentColourPullback_le
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι))
    (f g : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C) :
    colourEditCount (parentColourPullback τ ι f c₀)
        (parentColourPullback τ ι g c₀) ≤ colourEditCount f g := by
  apply sum_card_le_of_parentEmbedding τ ι hι
  intro X x hx
  have hne := (mem_changedLabels _ _ x).mp hx
  by_cases hX : ParentCrossing τ X.val
  · refine ⟨hX, ?_⟩
    simp only [mem_changedLabels]
    simpa only [parentColourPullback_crossing τ ι f c₀ X hX x,
      parentColourPullback_crossing τ ι g c₀ X hX x] using hne
  · exact False.elim (hne (by rw [parentColourPullback_collision τ ι f c₀ X hX x,
      parentColourPullback_collision τ ι g c₀ X hX x]))

omit [Fintype I] [∀ i, Fintype (V i)] in
/-- Agreement with an inherited source on crossing faces leaves only
the actual parent-collision assignment volume to pay. -/
theorem colourEditCount_parentColourPullback_collision_le
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (f : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C)
    (h : ∀ e : Face k J, LocalVertices W e.val → C)
    (hcross : ∀ (e : Face k J) (he : ParentCrossing τ e.val) (x : LocalVertices W e.val),
      h e x = f (imageFace τ e he) (LocalVertices.parentEmbedding τ ι e.val he x)) :
    colourEditCount h (parentColourPullback τ ι f c₀) ≤
      parentCollisionAssignmentMass (W := W) τ k := by
  unfold colourEditCount parentCollisionAssignmentMass parentCollisionFaces
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro e _
  by_cases he : ParentCrossing τ e.val
  · have heq : h e = parentColourPullback τ ι f c₀ e := by
      funext x
      rw [parentColourPullback_crossing τ ι f c₀ e he x]
      exact hcross e he x
    simp only [he, not_true_eq_false, ite_false, heq, changedLabels_self, Finset.card_empty]
    exact le_rfl
  · simpa only [he, not_false_eq_true, ite_true] using
      Finset.card_le_univ (changedLabels (h e) (parentColourPullback τ ι f c₀ e))

/-- Total child edits are at most the old actual edits plus the genuine
collision volume. The source on collision faces can be arbitrary. -/
theorem colourEditCount_parentColourPullback_le_of_crossing
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι))
    (f g : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C)
    (h : ∀ e : Face k J, LocalVertices W e.val → C)
    (hcross : ∀ (e : Face k J) (he : ParentCrossing τ e.val) (x : LocalVertices W e.val),
      h e x = f (imageFace τ e he) (LocalVertices.parentEmbedding τ ι e.val he x)) :
    colourEditCount h (parentColourPullback τ ι g c₀) ≤
      colourEditCount f g + parentCollisionAssignmentMass (W := W) τ k := by
  calc
    _ ≤ colourEditCount h (parentColourPullback τ ι f c₀) +
        colourEditCount (parentColourPullback τ ι f c₀) (parentColourPullback τ ι g c₀) :=
      colourEditCount_triangle _ _ _
    _ ≤ parentCollisionAssignmentMass (W := W) τ k + colourEditCount f g :=
      Nat.add_le_add (colourEditCount_parentColourPullback_collision_le τ ι f c₀ h hcross)
        (colourEditCount_parentColourPullback_le τ ι hι f g c₀)
    _ = _ := Nat.add_comm _ _

/-- The family energy normalization uses the actual child class size;
there is no additional multiplier for the number of child faces. -/
theorem colourEditMass_parentColourPullback_le_of_crossing
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (m : ℕ)
    (hsize : ∀ j, Fintype.card (W j) = m)
    (f g : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C)
    (h : ∀ e : Face k J, LocalVertices W e.val → C)
    (hcross : ∀ (e : Face k J) (he : ParentCrossing τ e.val) (x : LocalVertices W e.val),
      h e x = f (imageFace τ e he) (LocalVertices.parentEmbedding τ ι e.val he x)) :
    colourEditMass h (parentColourPullback τ ι g c₀) ≤
      ((colourEditCount f g : ℝ) + parentCollisionAssignmentMass (W := W) τ k) /
        (m : ℝ) ^ k := by
  rw [colourEditMass_eq_count_div_pow m hsize]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  exact_mod_cast colourEditCount_parentColourPullback_le_of_crossing τ ι hι f g c₀ h hcross

/-- With equal old and child class sizes, the sole inherited mass factor
is the ratio of actual face volumes. The collision mass is charged separately. -/
theorem colourEditMass_parentColourPullback_le_of_equal_sizes
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (n m : ℕ)
    (hn : 0 < n) (hm : 0 < m)
    (hV : ∀ i, Fintype.card (V i) = n)
    (hW : ∀ j, Fintype.card (W j) = m)
    (f g : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C)
    (h : ∀ e : Face k J, LocalVertices W e.val → C)
    (hcross : ∀ (e : Face k J) (he : ParentCrossing τ e.val) (x : LocalVertices W e.val),
      h e x = f (imageFace τ e he) (LocalVertices.parentEmbedding τ ι e.val he x)) :
    colourEditMass h (parentColourPullback τ ι g c₀) ≤
      ((n : ℝ) / m) ^ k * colourEditMass f g +
        (parentCollisionAssignmentMass (W := W) τ k : ℝ) / (m : ℝ) ^ k := by
  have hn' : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  have hm' : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  calc
    _ ≤ ((colourEditCount f g : ℝ) + parentCollisionAssignmentMass (W := W) τ k) /
        (m : ℝ) ^ k :=
      colourEditMass_parentColourPullback_le_of_crossing τ ι hι m hW f g c₀ h hcross
    _ = _ := by
      rw [colourEditMass_eq_count_div_pow n hV, div_pow]
      field_simp

/-- Normalize actual source errors by the retained vertex union. Parent
collision loss depends on the largest old class, not the number of children.
For common child size `m`, the denominator is exactly `(|J| * m)^k`. -/
theorem normalized_colourEditCount_parentColourPullback_le
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι))
    (hN : 0 < Fintype.card (Sigma W)) {M : ℝ} (hM : 0 ≤ M)
    (hmax : ∀ i, (Fintype.card (V i) : ℝ) ≤ M)
    (f g : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C)
    (h : ∀ e : Face k J, LocalVertices W e.val → C)
    (hcross : ∀ (e : Face k J) (he : ParentCrossing τ e.val) (x : LocalVertices W e.val),
      h e x = f (imageFace τ e he) (LocalVertices.parentEmbedding τ ι e.val he x)) :
    (k.factorial : ℝ) * colourEditCount h (parentColourPullback τ ι g c₀) /
        (Fintype.card (Sigma W) : ℝ) ^ k ≤
      (k.factorial : ℝ) * colourEditCount f g / (Fintype.card (Sigma W) : ℝ) ^ k +
        (k.choose 2 : ℝ) * (M / Fintype.card (Sigma W)) := by
  have hcount : (colourEditCount h (parentColourPullback τ ι g c₀) : ℝ) ≤
      (colourEditCount f g : ℝ) + parentCollisionAssignmentMass (W := W) τ k := by
    exact_mod_cast colourEditCount_parentColourPullback_le_of_crossing τ ι hι f g c₀ h hcross
  have hcollision := parentCollisionAssignmentMass_le_of_vertexEmbedding τ ι hι k hM hmax
  have htotal : (k.factorial : ℝ) * colourEditCount h (parentColourPullback τ ι g c₀) ≤
      (k.factorial : ℝ) * colourEditCount f g +
        (k.choose 2 : ℝ) * (M / Fintype.card (Sigma W)) *
          (Fintype.card (Sigma W) : ℝ) ^ k := by
    calc
      _ ≤ (k.factorial : ℝ) * ((colourEditCount f g : ℝ) +
          parentCollisionAssignmentMass (W := W) τ k) :=
        mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg _)
      _ = (k.factorial : ℝ) * colourEditCount f g +
          (k.factorial : ℝ) * parentCollisionAssignmentMass (W := W) τ k := by ring
      _ ≤ _ := add_le_add le_rfl hcollision
  have hpow : 0 < (Fintype.card (Sigma W) : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
  calc
    _ ≤ ((k.factorial : ℝ) * colourEditCount f g +
        (k.choose 2 : ℝ) * (M / Fintype.card (Sigma W)) *
          (Fintype.card (Sigma W) : ℝ) ^ k) / (Fintype.card (Sigma W) : ℝ) ^ k :=
      div_le_div_of_nonneg_right htotal (le_of_lt hpow)
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hpow)]

end SingletonTransfer.Regularity.FacePartition
