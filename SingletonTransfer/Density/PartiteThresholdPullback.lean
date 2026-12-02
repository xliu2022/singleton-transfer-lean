module

public import SingletonTransfer.Density.PartiteNetwork
public import SingletonTransfer.Regularity.ExplicitUniformCells
public import SingletonTransfer.Weighted.LocalConstraintsUnionBound

/-!
# Deterministic pullback of partite deletions through actual clone fibres

A base assignment is retained only when almost all of its actual clone
cell survives. Every surviving base copy then lifts by the finite union
bound. The cost of this pullback is bounded by the reciprocal retention
error, uniformly in the number or sizes of colour fibres.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedPartite

open scoped BigOperators
open Regularity Regularity.LocalVertices Regularity.UnaryPartition
open WeightedKernel Reduced.Sampling

universe u v
attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [Fintype I] [DecidableEq I]
  {X : Type v} [Fintype X] [DecidableEq X]

/-- Keep exactly the base assignments with sufficiently many surviving clones. -/
def thresholdPullback (P : UnaryPartition X) (R : Network k I (Fin P.size))
    (S : Network k I X) (θ : ℝ) : Network k I (Fin P.size) :=
  fun e => (R e).filter fun a =>
    1 - θ ≤ relativeDensity (S e) (labelCell (P.profile e.val) a)

omit [Fintype I] in
@[simp] theorem mem_thresholdPullback (P : UnaryPartition X)
    (R : Network k I (Fin P.size)) (S : Network k I X) (θ : ℝ)
    (e : Face k I) (a : e.val → Fin P.size) :
    a ∈ thresholdPullback P R S θ e ↔ a ∈ R e ∧
      1 - θ ≤ relativeDensity (S e) (labelCell (P.profile e.val) a) := by
  simp only [thresholdPullback, Finset.mem_filter]

omit [Fintype I] in
theorem thresholdPullback_subset (P : UnaryPartition X)
    (R : Network k I (Fin P.size)) (S : Network k I X) (θ : ℝ) :
    ∀ e, thresholdPullback P R S θ e ⊆ R e :=
  fun e => Finset.filter_subset _ (R e)

omit [Fintype I] [DecidableEq X] in
/-- The actual clone fibre of a base edge lies entirely in the cloned relation. -/
theorem clone_cell_subset (P : UnaryPartition X) (R : Network k I (Fin P.size))
    (e : Face k I) {a : e.val → Fin P.size} (ha : a ∈ R e) :
    labelCell (P.profile e.val) a ⊆ clone R P.label e := by
  intro x hx
  apply (mem_clone R P.label e x).mpr
  have h := (mem_labelCell _ _ _).mp hx
  change P.profile e.val x ∈ R e
  exact h ▸ ha

omit [Fintype I] in
/-- Deleted clone mass on one actual source cell is its missing density times
that cell's exact base probability, including zero-mass cells. -/
theorem mass_deleted_inter_cell (P : UnaryPartition X)
    (R : Network k I (Fin P.size)) (S : Network k I X)
    (e : Face k I) {a : e.val → Fin P.size} (ha : a ∈ R e) :
    mass (uniformWeight (e.val → X))
      ((clone R P.label e \ S e) ∩ labelCell (P.profile e.val) a) =
      (∏ i, P.labelMass (a i)) *
        (1 - relativeDensity (S e) (labelCell (P.profile e.val) a)) := by
  let Ω := labelCell (P.profile e.val) a
  have hΩ : Ω ⊆ clone R P.label e := clone_cell_subset P R e ha
  have heq : (clone R P.label e \ S e) ∩ Ω = Ω \ S e := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨hΩ h.1, h.2⟩, h.1⟩
  have hsum : mass (uniformWeight (e.val → X)) (Ω \ S e) +
      mass (uniformWeight (e.val → X)) (Ω ∩ S e) =
        mass (uniformWeight (e.val → X)) Ω := by
    change (∑ x ∈ Ω \ S e, uniformWeight (e.val → X) x) +
      (∑ x ∈ Ω ∩ S e, uniformWeight (e.val → X) x) = _
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Ω (S e)), Finset.sdiff_union_inter]
    rfl
  have hmass : mass (uniformWeight (e.val → X)) Ω = ∏ i, P.labelMass (a i) :=
    P.cellMass_profile_eq_prod a
  rw [Finset.inter_comm Ω (S e), mass_inter_labelCell_eq (P.profile e.val) (S e) a,
    P.cellMass_profile_eq_prod a, hmass] at hsum
  change mass (uniformWeight (e.val → X)) (Ω \ S e) +
    (∏ i, P.labelMass (a i)) * relativeDensity (S e) Ω =
      ∏ i, P.labelMass (a i) at hsum
  rw [heq]
  linarith only [hsum]

omit [Fintype I] in
/-- Threshold deletion on one face costs at most its actual clone deletion
mass divided by the threshold error. -/
theorem thresholdPullback_face_cost (P : UnaryPartition X)
    (R : Network k I (Fin P.size)) (S : Network k I X) (θ : ℝ) (e : Face k I) :
    θ * mass (piWeight (fun _ : e.val => P.labelMass))
        (R e \ thresholdPullback P R S θ e) ≤
      mass (uniformWeight (e.val → X)) (clone R P.label e \ S e) := by
  let D := R e \ thresholdPullback P R S θ e
  have hentry (a : e.val → Fin P.size) (ha : a ∈ D) :
      θ * (∏ i, P.labelMass (a i)) ≤
        mass (uniformWeight (e.val → X))
          ((clone R P.label e \ S e) ∩ labelCell (P.profile e.val) a) := by
    obtain ⟨hR, hS⟩ := Finset.mem_sdiff.mp ha
    have hn : ¬ 1 - θ ≤ relativeDensity (S e) (labelCell (P.profile e.val) a) :=
      fun hd => hS ((mem_thresholdPullback P R S θ e a).mpr ⟨hR,hd⟩)
    have hd : θ ≤ 1 - relativeDensity (S e) (labelCell (P.profile e.val) a) := by
      linarith only [lt_of_not_ge hn]
    rw [mass_deleted_inter_cell P R S e hR]
    simpa only [mul_comm θ] using mul_le_mul_of_nonneg_left hd
      (Finset.prod_nonneg fun i _ => P.labelMass_nonneg (a i))
  calc
    _ = ∑ a ∈ D, θ * (∏ i, P.labelMass (a i)) := by
      simp only [mass, piWeight, Finset.mul_sum, D]
    _ ≤ ∑ a ∈ D, mass (uniformWeight (e.val → X))
        ((clone R P.label e \ S e) ∩ labelCell (P.profile e.val) a) :=
      Finset.sum_le_sum hentry
    _ ≤ ∑ a, mass (uniformWeight (e.val → X))
        ((clone R P.label e \ S e) ∩ labelCell (P.profile e.val) a) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
        (fun a _ _ => mass_nonneg (fun x => by dsimp [uniformWeight]; positivity) _)
    _ = _ := sum_mass_inter_labelCell (P.profile e.val) _

/-- The total weighted cost is controlled before the number of base colours. -/
theorem thresholdPullback_cost (P : UnaryPartition X)
    (R : Network k I (Fin P.size)) (S : Network k I X) (θ : ℝ) :
    θ * editCost R (thresholdPullback P R S θ) P.labelMass ≤
      editCost (clone R P.label) S (uniformWeight X) := by
  rw [editCost, Finset.mul_sum, editCost]
  apply Finset.sum_le_sum
  intro e _
  rw [pi_uniformWeight]
  exact thresholdPullback_face_cost P R S θ e

variable [Nonempty X]

omit [Fintype I] [Nonempty X] in
/-- High conditional clone density forces every coordinate cell to be nonempty. -/
theorem cells_nonempty_of_density_pos (P : UnaryPartition X)
    (e : Face k I) (S : Finset (e.val → X)) (a : e.val → Fin P.size)
    (h : 0 < relativeDensity S (labelCell (P.profile e.val) a)) :
    ∀ i, (labelCell P.label (a i)).Nonempty := by
  have hΩ : (labelCell (P.profile e.val) a).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, relativeDensity_empty] at h
    exact (lt_irrefl (0 : ℝ)) h
  obtain ⟨x,hx⟩ := hΩ
  intro i
  exact ⟨x i, (mem_labelCell _ _ _).mpr (congrFun ((mem_labelCell _ _ _).mp hx) i)⟩

/-- Any surviving base copy would lift to a surviving actual clone copy.
The source may have isolated vertices: their representatives use the
ambient fallback probability law and do not affect the local constraints. -/
theorem thresholdPullback_free (F : KGraph k I) (P : UnaryPartition X)
    (R : Network k I (Fin P.size)) (S : Network k I X) {θ : ℝ}
    (hθ : θ < 1) (hbudget : (F.edges.card : ℝ) * θ < 1)
    (hfree : copies F S = ∅) : copies F (thresholdPullback P R S θ) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let μ : I → X → ℝ := fun i => P.representativeWeight (x i)
  let A : F.edges → Finset I := fun e => e.val
  let T : ∀ e : F.edges, Finset (A e → X) := fun e => S ⟨e.val, F.uniform e.val e.property⟩
  have hμ i : Palette.IsProbabilityWeight (μ i) := P.isProbabilityWeight_representativeWeight (x i)
  have hT (e : F.edges) :
      1 - θ ≤ mass (piWeight (fun i : A e => μ i.val)) (T e) := by
    let f : Face k I := ⟨e.val, F.uniform e.val e.property⟩
    have hd := ((mem_thresholdPullback P R S θ f _).mp
      ((mem_copies F _ x).mp hx f e.property)).2
    have hcell := cells_nonempty_of_density_pos P f (S f) (fun i => x i.val)
      ((sub_pos.mpr hθ).trans_le hd)
    have heq : (fun i : A e => μ i.val) = fun i : f.val => P.cellWeight (x i.val) := by
      funext i
      exact P.representativeWeight_of_nonempty (x i.val) (hcell i)
    rw [heq, P.mass_pi_cellWeight (fun i : f.val => x i.val) (T e)]
    exact hd.trans_eq (relativeDensity_decidableEq_eq _ _ _ _)
  obtain ⟨y, hy⟩ := exists_assignment_of_local_mass μ hμ A T hT
    (by simpa only [Fintype.card_coe] using hbudget)
  have hc : y ∈ copies F S := by
    apply (mem_copies F S y).mpr
    intro e he
    exact hy ⟨e.val, he⟩
  rw [hfree] at hc
  exact Finset.notMem_empty _ hc

end SingletonTransfer.WeightedPartite
