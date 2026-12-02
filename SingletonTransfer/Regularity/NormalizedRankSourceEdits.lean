module

public import SingletonTransfer.Regularity.ParentDecodedSourceEdits
public import SingletonTransfer.Regularity.HostEdgeWeight
public import SingletonTransfer.Regularity.RetainedRankEditBudget

/-!
# General-rank normalization of actual decoded host edits

The old edits, parent collisions and child decoder edits are all counts
of actual unordered sets. Exact factorial normalization gives the same
three-term budget at every rank, with the birthday coefficient choose(k,2).
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators
open VertexRefinement

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I]
  {V : I → Type v} [∀ i, Fintype (V i)]
  {J : Type w} [Fintype J] {W : J → Type z} [∀ j, Fintype (W j)]
  {C : Type t} {k M : ℕ}

/-- Actual decoded source edits at arbitrary rank, normalized by the
retained vertex order and with the true parent-collision coefficient. -/
theorem normalized_rank_decoded_parentSource_le
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (n m : ℕ)
    (hW : ∀ j, Fintype.card (W j) = m)
    (hN : 0 < Fintype.card (Sigma W))
    (hV : ∀ i, (Fintype.card (V i) : ℝ) ≤ n)
    (f g : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C)
    (h : ∀ e : Face k J, LocalVertices W e.val → C)
    (hcross : ∀ (e : Face k J) (he : ParentCrossing τ e.val) (x : LocalVertices W e.val),
      h e x = f (imageFace τ e he) (LocalVertices.parentEmbedding τ ι e.val he x))
    (L : ∀ e : Face k J, LocalVertices W e.val → Fin M)
    (decode : ∀ _e : Face k J, Fin M → C) {ν β : ℝ} (hν : 0 ≤ ν) (hβ : 0 ≤ β)
    (hold : ∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ ν * (n : ℝ) ^ k)
    (hdecode : ∀ e, ((changedLabels (parentColourPullback τ ι g c₀ e)
      (decode e ∘ L e)).card : ℝ) ≤ β * (m : ℝ) ^ k) :
    (k.factorial : ℝ) * colourEditCount h (fun e => decode e ∘ L e) /
        (Fintype.card (Sigma W) : ℝ) ^ k ≤
      ν * (((Fintype.card I : ℝ) * n) / Fintype.card (Sigma W)) ^ k +
        (k.choose 2 : ℝ) * ((n : ℝ) / Fintype.card (Sigma W)) + β := by
  have hvolume : (Fintype.card (Sigma W) : ℝ) = (Fintype.card J : ℝ) * m := by
    simp only [Fintype.card_sigma, hW, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_id]
  have hpow : 0 < (Fintype.card (Sigma W) : ℝ) ^ k :=
    pow_pos (Nat.cast_pos.mpr hN) k
  have hcount := colourEditCount_decoded_parentSource_le τ ι hι n m f g c₀ h hcross
    L decode hold hdecode
  have hcollision := parentCollisionAssignmentMass_le_of_vertexEmbedding τ ι hι k
    (Nat.cast_nonneg n) hV
  have ho : (k.factorial : ℝ) * (((Fintype.card I).choose k : ℝ) * ν * (n : ℝ) ^ k) ≤
      ν * ((Fintype.card I : ℝ) * n) ^ k := by
    have hb := mul_le_mul_of_nonneg_right
      (SelectorParameters.factorial_mul_choose_le_pow k (Fintype.card I))
      (mul_nonneg hν (pow_nonneg (Nat.cast_nonneg n) k))
    simpa only [mul_pow] using (show
      (k.factorial : ℝ) * (((Fintype.card I).choose k : ℝ) * ν * (n : ℝ) ^ k) ≤
        ν * ((Fintype.card I : ℝ) ^ k * (n : ℝ) ^ k) by nlinarith only [hb])
  have hd : (k.factorial : ℝ) * (((Fintype.card J).choose k : ℝ) * β * (m : ℝ) ^ k) ≤
      β * (Fintype.card (Sigma W) : ℝ) ^ k := by
    rw [hvolume, mul_pow]
    have hb := mul_le_mul_of_nonneg_right
      (SelectorParameters.factorial_mul_choose_le_pow k (Fintype.card J))
      (mul_nonneg hβ (pow_nonneg (Nat.cast_nonneg m) k))
    nlinarith only [hb]
  have ht := mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg k.factorial)
  have htotal : (k.factorial : ℝ) * colourEditCount h (fun e => decode e ∘ L e) ≤
      ν * ((Fintype.card I : ℝ) * n) ^ k +
        (k.choose 2 : ℝ) * ((n : ℝ) / Fintype.card (Sigma W)) *
          (Fintype.card (Sigma W) : ℝ) ^ k +
        β * (Fintype.card (Sigma W) : ℝ) ^ k := by
    linarith only [ht, ho, hd, hcollision]
  apply (div_le_iff₀ hpow).mpr
  calc
    _ ≤ _ := htotal
    _ = _ := by
      rw [div_pow]
      field_simp

/-- The original-host denominator is no larger than the retained-domain
bound. Source extension introduces no edits outside retained crossing sets. -/
theorem normalized_liftFaceSource_le_retained
    {A : Type*} [Fintype A] [DecidableEq A]
    (ι : Sigma W ↪ A) (H : Finset A → C)
    (f : ∀ e : Face k J, LocalVertices W e.val → C)
    (hR : 0 < Fintype.card (Sigma W)) :
    (k.factorial : ℝ) * (changedLabels H (liftFaceSource H ι f)).card /
        (Fintype.card A : ℝ) ^ k ≤
      (k.factorial : ℝ) * colourEditCount (hostFaceSource (fun E => H (E.image ι))) f /
        (Fintype.card (Sigma W) : ℝ) ^ k := by
  rw [card_changedLabels_liftFaceSource]
  have hcard : (Fintype.card (Sigma W) : ℝ) ≤ Fintype.card A := by
    exact_mod_cast Fintype.card_le_of_injective ι ι.injective
  exact div_le_div_of_nonneg_left (by positivity)
    (pow_pos (Nat.cast_pos.mpr hR) k)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard k)

end SingletonTransfer.Regularity.FacePartition
