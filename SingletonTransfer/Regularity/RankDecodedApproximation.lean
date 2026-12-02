module

public import SingletonTransfer.Regularity.DecodedLabelEdits
public import SingletonTransfer.Regularity.RankColourApproximation
public import SingletonTransfer.Regularity.ComplexLabelEdits

/-!
# Global error of actual rank approximation

The fibrewise decoder supplied by rank approximation is evaluated at the
lower profile of the actual vertices. Its global error is the same fraction
as its error on each lower boundary. Changes in those lower profiles are
explicitly charged when another approximation is composed with it.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {r : ℕ} {a : ℕ → ℕ}

/-- Boundary-wise rank decoding has the same global error on the actual face.
The local lower profile is read from the vertices; no independent profile
choices or extra factor for the number of profiles are introduced. -/
theorem decoded_rank_edit_bound
    (P : Labeling V r a) (Q : Labeling V (r + 1) a)
    {c : ℕ} (f : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin c)
    (decode : ∀ e : Face (r + 1) I,
      Profile e.val r a → Fin (a (r + 1)) → Fin c)
    {ν : ℝ}
    (herror : ∀ e p, (((relation P p e.val).filter
      (fun x => f e x ≠ decode e (restrictProfile p e.val) (Q.topLabel e x))).card : ℝ) ≤
        ν * (relation P p e.val).card) (e : Face (r + 1) I) :
    ((changedLabels (f e) (fun x =>
      decode e (ofAssignment (P.restrict e.val) x) (Q.topLabel e x))).card : ℝ) ≤
        ν * Fintype.card (LocalVertices V e.val) := by
  apply decoded_label_edit_bound_of_nonempty_fibers
    (ofAssignment (P.restrict e.val)) (f e) (Q.topLabel e) (decode e)
  intro p hp
  have hp' : (fiber (P.restrict e.val) p).Nonempty := by
    simpa only [local_labelCell_eq_fiber] using hp
  obtain ⟨x, hx⟩ := exists_global_profile_of_local_fiber_nonempty P e.val p hp'
  have hcell : labelCell (ofAssignment (P.restrict e.val)) p =
      relation P (ofAssignment P x) e.val := by
    rw [← hx, local_labelCell_eq_fiber, fiber_restrict_eq_relation]
  rw [hcell, ← hx]
  convert herror e (ofAssignment P x) using 1
  apply congrArg (fun A : Finset (LocalVertices V e.val) => (A.card : ℝ))
  ext y
  simp only [Finset.mem_filter]

/-- The direct rank construction now records both its original local error
and the resulting global actual-face error. -/
theorem exists_regular_equitable_rank_colour_approximation_global_bound
    (r c q : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (a : ℕ → ℕ) (δ : ℕ → ℝ) (hr : 1 ≤ r) (hc : 0 < c)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j)
    (hq : 0 < q) (hδ : ∀ j ∈ Finset.Icc 2 r, 0 ≤ δ j)
    (hnew : 0 < δ (r + 1)) :
    ∃ δsrc : ℝ, 0 < δsrc ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ P : Labeling V r a, RegularCells P (fun _ => q) δ → EquitableCells P →
          (∑ j ∈ Finset.Icc 2 r, ((Fintype.card I).choose j : ℝ) * δ j) ≤
            (1 / 2 : ℝ) / Fintype.card (Profile I r a) →
          ∀ f : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin c,
            (∀ e p, (relation P p e.val).Nonempty → ∀ i,
              RegularOn ((relation P p e.val).filter (fun x => f e x = i))
                (relation P p e.val) (FacePartition.FaceTest q e)
                (relativeDensity ((relation P p e.val).filter (fun x => f e x = i))
                  (relation P p e.val)) δsrc) →
            ∃ (Q : Labeling V (r + 1) a)
              (decode : ∀ e : Face (r + 1) I,
                Profile e.val r a → Fin (a (r + 1)) → Fin c),
              Q.truncate (Nat.le_succ r) = P ∧
              RegularCells Q (fun _ => q) δ ∧ EquitableCells Q ∧
              (∀ e p, (((relation P p e.val).filter
                (fun x => f e x ≠ decode e (restrictProfile p e.val) (Q.topLabel e x))).card : ℝ) ≤
                  (2 * c / a (r + 1) : ℝ) * (relation P p e.val).card) ∧
              (∀ e, ((changedLabels (f e) (fun x =>
                decode e (ofAssignment (P.restrict e.val) x) (Q.topLabel e x))).card : ℝ) ≤
                  (2 * c / a (r + 1) : ℝ) * Fintype.card (LocalVertices V e.val)) := by
  obtain ⟨δsrc, hδsrc, N, hN, hbuild⟩ :=
    exists_regular_equitable_rank_colour_approximation_bound.{u, v}
      r c q I a δ hr hc ha1 ha hq hδ hnew
  refine ⟨δsrc, hδsrc, N, hN, ?_⟩
  intro n hn V _ _ hsize P hreg heq hbudget f hsource
  obtain ⟨Q, decode, htrunc, hQreg, hQeq, herror⟩ :=
    hbuild n hn V hsize P hreg heq hbudget f hsource
  exact ⟨Q, decode, htrunc, hQreg, hQeq, herror,
    decoded_rank_edit_bound P Q f decode herror⟩

omit [∀ i, Nonempty (V i)] in
/-- Composing profile-dependent decoders after actual lower-layer edits
adds the sum of the actual face-edit proportions to the two decoding losses.
This statement can be applied to the restriction of a hierarchy to any face. -/
theorem decoded_comp_error_bound_of_hierarchy_edits
    (P P' : Labeling V r a) {C : Type w} {D : Type z} {E : Type t}
    (f : (∀ i, V i) → C) (g : (∀ i, V i) → D) (h : (∀ i, V i) → E)
    (decode : Profile I r a → D → C) (decode' : Profile I r a → E → D)
    (η : ↥(completeFaces (I := I) r) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y) (P'.label Y)).card : ℝ) ≤
      η Y * Fintype.card (LocalVertices V Y.val))
    {ν μ : ℝ}
    (hfirst : ((changedLabels f (fun x => decode (ofAssignment P x) (g x))).card : ℝ) ≤
      ν * Fintype.card (∀ i, V i))
    (hsecond : ((changedLabels g (fun x => decode' (ofAssignment P' x) (h x))).card : ℝ) ≤
      μ * Fintype.card (∀ i, V i)) :
    ((changedLabels f (fun x =>
      decode (ofAssignment P' x) (decode' (ofAssignment P' x) (h x)))).card : ℝ) ≤
        (ν + μ + ∑ Y, η Y) * Fintype.card (∀ i, V i) := by
  have hprofile := changedProfiles_edit_bound P P' η hedit
  simpa only [Finset.inter_univ, Finset.card_univ] using
    decoded_label_comp_error_bound (ofAssignment P) (ofAssignment P')
      f g h decode decode' Finset.univ
      (by simpa only [Finset.inter_univ, Finset.card_univ] using hfirst)
      (by simpa only [Finset.inter_univ, Finset.card_univ] using hsecond)
      (by simpa only [Finset.inter_univ, Finset.card_univ] using hprofile)

end SingletonTransfer.Regularity.ComplexPartition
