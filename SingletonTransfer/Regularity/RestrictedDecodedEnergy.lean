module

public import SingletonTransfer.Regularity.DecodedHierarchyEnergy
public import SingletonTransfer.Regularity.ComplexRefinement

/-!
# Compatible hierarchy decoding on every actual constituent

One shared hierarchy decoder restricts to each constituent. Its decoded
actual profile factors through the new local profile. A global profile
error bound bounds each local error fraction by exact cylinder counts.
Thus no unrelated constituent decoders or volume assumptions are needed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex WeightedKernel Reduced.Sampling LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [restrictedEnergyDecEqI : DecidableEq I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {s : ℕ} {a b : ℕ → ℕ}

omit [∀ i, Fintype (V i)] in
/-- The same compatible decoder determines decoded profiles on every actual
index subset from its new local profile. -/
theorem decoded_restrict_profile_factors (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s),
      Profile Y.val s b → Fin (a Y.val.card)) (X : Finset I) :
    (ofAssignment ((Q.decode decode).restrict X)).FactorsThrough
      (ofAssignment (Q.restrict X)) := by
  intro x y hxy
  let z : LocalVertices V (Finset.univ \ X) := Classical.choice inferInstance
  have hx := ofAssignment_restrict Q X (joinGlobal X x z)
  have hy := ofAssignment_restrict Q X (joinGlobal X y z)
  simp only [globalRestrict_joinGlobal_left] at hx hy
  have hrestrict : restrictProfile (ofAssignment Q (joinGlobal X x z)) X =
      restrictProfile (ofAssignment Q (joinGlobal X y z)) X := hx.symm.trans (hxy.trans hy)
  have h := decodeProfile_restrict_eq_of_restrict_eq decode X hrestrict
  have hx' := ofAssignment_restrict (Q.decode decode) X (joinGlobal X x z)
  have hy' := ofAssignment_restrict (Q.decode decode) X (joinGlobal X y z)
  simp only [globalRestrict_joinGlobal_left, ofAssignment_decode] at hx' hy'
  exact hx'.trans (h.trans hy'.symm)

/-- A common global profile-error fraction also bounds the actual error on
each restricted profile, including the empty index subset. -/
theorem restricted_profile_edit_bound (P Q : Labeling V s a) (X : Finset I)
    {η : ℝ}
    (hedit : ((changedLabels (ofAssignment P) (ofAssignment Q)).card : ℝ) ≤
      η * Fintype.card (∀ i, V i)) :
    ((changedLabels (ofAssignment (P.restrict X))
      (ofAssignment (Q.restrict X))).card : ℝ) ≤
        η * Fintype.card (LocalVertices V X) := by
  have hsub : globalCylinder X (changedLabels (ofAssignment (P.restrict X))
      (ofAssignment (Q.restrict X))) ⊆ changedLabels (ofAssignment P) (ofAssignment Q) := by
    intro x hx
    rw [mem_globalCylinder, mem_changedLabels, ofAssignment_restrict,
      ofAssignment_restrict] at hx
    rw [mem_changedLabels]
    exact fun heq => hx (congrArg (fun p => restrictProfile p X) heq)
  have hc : ((globalCylinder X (changedLabels (ofAssignment (P.restrict X))
      (ofAssignment (Q.restrict X)))).card : ℝ) ≤
        η * Fintype.card (∀ i, V i) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hedit
  rw [card_globalCylinder, card_global_eq_mul (V := V) X,
    Nat.cast_mul, Nat.cast_mul, ← mul_assoc] at hc
  exact (mul_le_mul_iff_left₀
    (Nat.cast_pos.mpr (Fintype.card_pos (α := LocalVertices V (Finset.univ \ X))))).mp
      (by simpa only [mul_comm] using hc)

/-- The actual global compatible face decoder retains every constituent's
profile energy. The conservative error sums all selected ambient faces. -/
theorem partitionEnergy_restrict_decoded_hierarchy_le
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s),
      Profile Y.val s b → Fin (a Y.val.card))
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (herror : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val))
    (X : Finset I) (f : LocalVertices V X → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    partitionEnergy (uniformWeight (LocalVertices V X)) (ofAssignment (P.restrict X)) f ≤
      partitionEnergy (uniformWeight (LocalVertices V X)) (ofAssignment (Q.restrict X)) f +
        2 * ∑ Y, η Y := by
  have hglobal : ((changedLabels (ofAssignment P)
      (ofAssignment (Q.decode decode))).card : ℝ) ≤
        (∑ Y, η Y) * Fintype.card (∀ i, V i) := by
    have hdec : restrictedEnergyDecEqI = Classical.decEq I := Subsingleton.elim _ _
    have herror' := herror
    rw [hdec] at herror' ⊢
    exact changedProfiles_edit_bound P (Q.decode decode) η herror'
  have hlocal := restricted_profile_edit_bound P (Q.decode decode) X hglobal
  have happrox := partitionEnergy_uniform_le_of_approximate_refinement hf
    (ofAssignment (P.restrict X)) (ofAssignment ((Q.decode decode).restrict X)) id
  have hcard : (0 : ℝ) < Fintype.card (LocalVertices V X) := Nat.cast_pos.mpr Fintype.card_pos
  have hfrac : (((changedLabels (ofAssignment (P.restrict X))
      (ofAssignment ((Q.decode decode).restrict X))).card : ℝ) /
      Fintype.card (LocalVertices V X)) ≤ ∑ Y, η Y := (div_le_iff₀ hcard).mpr hlocal
  have hmono := partitionEnergy_mono (μ := uniformWeight (LocalVertices V X))
    isProbabilityWeight_uniformWeight.1
    (ofAssignment ((Q.decode decode).restrict X)) (ofAssignment (Q.restrict X)) f
    (decoded_restrict_profile_factors Q decode X)
  have hscaled := mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 2)
  simp only [Function.id_comp] at happrox
  linarith only [happrox, hmono, hscaled]

end SingletonTransfer.Regularity.ComplexPartition
