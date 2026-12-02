module

public import SingletonTransfer.Regularity.ParentHostSourceEdits

/-!
# Decoding the retained source after actual vertex refinement

The old per-face recolouring errors are counted before vertex refinement.
The new decoder is evaluated on actual child labels. Its local errors add
only after the inherited old errors and parent-collision volume have been
charged. At rank two, normalization by the retained vertex count gives the
old-to-retained volume ratio, one parent-collision term, and the new local
decoder tolerance.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators
open VertexRefinement

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [parentDecodedDecEqI : DecidableEq I]
  {V : I → Type v} [∀ i, Fintype (V i)]
  {C : Type t} {k : ℕ}

/-- A uniform local actual error bound is summed over exactly the old faces. -/
theorem colourEditCount_le_of_face_budget
    (f g : ∀ e : Face k I, LocalVertices V e.val → C) {B : ℝ}
    (hlocal : ∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ B) :
    (colourEditCount f g : ℝ) ≤ ((Fintype.card I).choose k : ℝ) * B := by
  unfold colourEditCount
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _e : Face k I, B := by
      apply Finset.sum_le_sum
      intro e _
      convert hlocal e using 1
      congr
      exact Subsingleton.elim _ _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Face.card, nsmul_eq_mul]

variable {J : Type w} [Fintype J]
  {W : J → Type z} [∀ j, Fintype (W j)] {M : ℕ}

/-- The final decoder's actual total error consists of the old face budget,
the genuine parent-collision volume, and its own new face budget.
Here `L` can be the actual `Q.topLabel` returned by the rank-two construction. -/
theorem colourEditCount_decoded_parentSource_le
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (n m : ℕ)
    (f g : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C)
    (h : ∀ e : Face k J, LocalVertices W e.val → C)
    (hcross : ∀ (e : Face k J) (he : ParentCrossing τ e.val) (x : LocalVertices W e.val),
      h e x = f (imageFace τ e he) (LocalVertices.parentEmbedding τ ι e.val he x))
    (L : ∀ e : Face k J, LocalVertices W e.val → Fin M)
    (decode : ∀ _e : Face k J, Fin M → C) {ν β : ℝ}
    (hold : ∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ ν * (n : ℝ) ^ k)
    (hdecode : ∀ e, ((changedLabels (parentColourPullback τ ι g c₀ e)
      (decode e ∘ L e)).card : ℝ) ≤ β * (m : ℝ) ^ k) :
    (colourEditCount h (fun e => decode e ∘ L e) : ℝ) ≤
      ((Fintype.card I).choose k : ℝ) * ν * (n : ℝ) ^ k +
        parentCollisionAssignmentMass (W := W) τ k +
        ((Fintype.card J).choose k : ℝ) * β * (m : ℝ) ^ k := by
  have htriangle : (colourEditCount h (fun e => decode e ∘ L e) : ℝ) ≤
      (colourEditCount h (parentColourPullback τ ι g c₀) : ℝ) +
        colourEditCount (parentColourPullback τ ι g c₀) (fun e => decode e ∘ L e) := by
    exact_mod_cast colourEditCount_triangle h (parentColourPullback τ ι g c₀)
      (fun e => decode e ∘ L e)
  have hinherited : (colourEditCount h (parentColourPullback τ ι g c₀) : ℝ) ≤
      (colourEditCount f g : ℝ) + parentCollisionAssignmentMass (W := W) τ k := by
    exact_mod_cast colourEditCount_parentColourPullback_le_of_crossing τ ι hι f g c₀ h hcross
  have ho := colourEditCount_le_of_face_budget f g hold
  have hd := colourEditCount_le_of_face_budget (parentColourPullback τ ι g c₀)
    (fun e => decode e ∘ L e) hdecode
  linarith

/-- For one actual host set-colouring, crossing compatibility is proved
by the vertex embedding and need not be supplied as an assumption. -/
theorem colourEditCount_host_decoded_parentSource_le
    (H : Finset (Sigma V) → C) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (n m : ℕ)
    (g : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C)
    (L : ∀ e : Face k J, LocalVertices W e.val → Fin M)
    (decode : ∀ _e : Face k J, Fin M → C) {ν β : ℝ}
    (hold : ∀ e, ((changedLabels (hostFaceSource H e) (g e)).card : ℝ) ≤ ν * (n : ℝ) ^ k)
    (hdecode : ∀ e, ((changedLabels (parentColourPullback τ ι g c₀ e)
      (decode e ∘ L e)).card : ℝ) ≤ β * (m : ℝ) ^ k) :
    (colourEditCount (hostFaceSource (fun E => H (E.image (vertexMap τ ι))))
        (fun e => decode e ∘ L e) : ℝ) ≤
      ((Fintype.card I).choose k : ℝ) * ν * (n : ℝ) ^ k +
        parentCollisionAssignmentMass (W := W) τ k +
        ((Fintype.card J).choose k : ℝ) * β * (m : ℝ) ^ k :=
  colourEditCount_decoded_parentSource_le τ ι hι n m (hostFaceSource H) g c₀ _
    (hostFaceSource_parentEmbedding H τ ι) L decode hold hdecode

private theorem two_mul_choose_two_le_sq (r : ℕ) :
    (2 : ℝ) * r.choose 2 ≤ (r : ℝ) ^ 2 := by
  have hnat : 2 * r.choose 2 ≤ r ^ 2 := by
    calc
      _ = (r * (r - 1) / 2) * 2 := by rw [Nat.choose_two_right, Nat.mul_comm]
      _ ≤ r * (r - 1) := Nat.div_mul_le_self _ _
      _ ≤ r * r := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = _ := (pow_two r).symm
  exact_mod_cast hnat

/-- In rank two the genuine retained order is `|J| * m`. Old errors pay
only the old-to-retained vertex-volume ratio; collisions cost `n / (|J| * m)`;
the newly decoded child source costs at most its local tolerance `β`. -/
theorem normalized_pair_decoded_parentSource_le
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (n m : ℕ)
    (hV : ∀ i, Fintype.card (V i) = n)
    (hW : ∀ j, Fintype.card (W j) = m)
    (hN : 0 < Fintype.card (Sigma W))
    (f g : ∀ e : Face 2 I, LocalVertices V e.val → C) (c₀ : C)
    (h : ∀ e : Face 2 J, LocalVertices W e.val → C)
    (hcross : ∀ (e : Face 2 J) (he : ParentCrossing τ e.val) (x : LocalVertices W e.val),
      h e x = f (imageFace τ e he) (LocalVertices.parentEmbedding τ ι e.val he x))
    (L : ∀ e : Face 2 J, LocalVertices W e.val → Fin M)
    (decode : ∀ _e : Face 2 J, Fin M → C) {ν β : ℝ} (hν : 0 ≤ ν) (hβ : 0 ≤ β)
    (hold : ∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ ν * (n : ℝ) ^ 2)
    (hdecode : ∀ e, ((changedLabels (parentColourPullback τ ι g c₀ e)
      (decode e ∘ L e)).card : ℝ) ≤ β * (m : ℝ) ^ 2) :
    2 * (colourEditCount h (fun e => decode e ∘ L e) : ℝ) /
        ((Fintype.card J : ℝ) * m) ^ 2 ≤
      ν * (((Fintype.card I : ℝ) * n) / ((Fintype.card J : ℝ) * m)) ^ 2 +
        (n : ℝ) / ((Fintype.card J : ℝ) * m) + β := by
  have hvolume : Fintype.card (Sigma W) = Fintype.card J * m := by
    simp only [Fintype.card_sigma, hW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_id]
  have hvolume' : (Fintype.card (Sigma W) : ℝ) = (Fintype.card J : ℝ) * m := by
    exact_mod_cast hvolume
  have hpos : 0 < (Fintype.card J : ℝ) * m := by
    rw [← hvolume']
    exact Nat.cast_pos.mpr hN
  have hJ : (Fintype.card J : ℝ) ≠ 0 := left_ne_zero_of_mul (ne_of_gt hpos)
  have hm : (m : ℝ) ≠ 0 := right_ne_zero_of_mul (ne_of_gt hpos)
  have hcount := colourEditCount_decoded_parentSource_le τ ι hι n m f g c₀ h hcross
    L decode hold hdecode
  have hcollision : 2 * (parentCollisionAssignmentMass (W := W) τ 2 : ℝ) ≤
      (n : ℝ) / ((Fintype.card J : ℝ) * m) * ((Fintype.card J : ℝ) * m) ^ 2 := by
    have hb := parentCollisionAssignmentMass_le_of_vertexEmbedding τ ι hι 2
      (Nat.cast_nonneg n) (fun i => by rw [hV i])
    rw [hvolume'] at hb
    norm_num at hb ⊢
    exact hb
  have ho : 2 * (((Fintype.card I).choose 2 : ℝ) * ν * (n : ℝ) ^ 2) ≤
      ν * ((Fintype.card I : ℝ) * n) ^ 2 := by
    calc
      _ = (2 * ((Fintype.card I).choose 2 : ℝ)) * (ν * (n : ℝ) ^ 2) := by ring
      _ ≤ (Fintype.card I : ℝ) ^ 2 * (ν * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (two_mul_choose_two_le_sq _)
          (mul_nonneg hν (sq_nonneg _))
      _ = _ := by ring
  have hd : 2 * (((Fintype.card J).choose 2 : ℝ) * β * (m : ℝ) ^ 2) ≤
      β * ((Fintype.card J : ℝ) * m) ^ 2 := by
    calc
      _ = (2 * ((Fintype.card J).choose 2 : ℝ)) * (β * (m : ℝ) ^ 2) := by ring
      _ ≤ (Fintype.card J : ℝ) ^ 2 * (β * (m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (two_mul_choose_two_le_sq _)
          (mul_nonneg hβ (sq_nonneg _))
      _ = _ := by ring
  have htotal : 2 * (colourEditCount h (fun e => decode e ∘ L e) : ℝ) ≤
      ν * ((Fintype.card I : ℝ) * n) ^ 2 +
        (n : ℝ) / ((Fintype.card J : ℝ) * m) * ((Fintype.card J : ℝ) * m) ^ 2 +
        β * ((Fintype.card J : ℝ) * m) ^ 2 := by
    linarith only [hcount, ho, hd, hcollision]
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  calc
    _ ≤ _ := htotal
    _ = _ := by
      rw [div_pow]
      field_simp [hJ, hm]

end SingletonTransfer.Regularity.FacePartition
