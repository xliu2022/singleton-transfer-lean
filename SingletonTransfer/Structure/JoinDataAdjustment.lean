module

public import SingletonTransfer.Structure.PartitionJoinEquiv
public import SingletonTransfer.Structure.JoinGeneralEditLimits

/-!
# Deleting excess data vertices in a finite join

Retained data vertices induce the actual smaller data graph.  Deleted
data vertices are reassigned to one existing root class, so the ambient
order is unchanged.  Only edges incident with reassigned vertices can
change.  All identifications and new root classes are explicit.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v w
variable {k : ℕ} {D : Type u} {I : Type v} {R : I → Type w}
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

def adjustedJoinLabel (S : Finset D) (i₀ : I) : JoinVertex D R → Option I
  | Sum.inl x => if x ∈ S then none else some i₀
  | Sum.inr x => some x.1

abbrev adjustedJoinRoots (S : Finset D) (i₀ : I) (i : I) :=
  ↥(labelFiber (adjustedJoinLabel (R := R) S i₀) (some i))

def adjustedJoin (B : KGraph k D) (S : Finset D) (i₀ : I) : KGraph k (JoinVertex D R) :=
  partitionJoin (adjustedJoinLabel S i₀) (embeddedData B R)

omit [Fintype D] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem adjustedJoinLabel_data_eq_none (S : Finset D) (i₀ : I) (x : D) :
    adjustedJoinLabel (R := R) S i₀ (Sum.inl x) = none ↔ x ∈ S := by
  simp only [adjustedJoinLabel]
  split <;> simp_all

def adjustedJoinDataEquiv (S : Finset D) (i₀ : I) :
    S ≃ labelFiber (adjustedJoinLabel (R := R) S i₀) none :=
  Equiv.ofBijective (fun x =>
    ⟨Sum.inl x.val, (mem_labelFiber _ _ _).mpr
      ((adjustedJoinLabel_data_eq_none S i₀ x.val).mpr x.property)⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
    · intro x
      rcases x with ⟨x, hx⟩
      rcases x with x | ⟨i, x⟩
      · have h := (adjustedJoinLabel_data_eq_none S i₀ x).mp
          ((mem_labelFiber _ _ _).mp hx)
        exact ⟨⟨x, h⟩, rfl⟩
      · have h := (mem_labelFiber _ _ _).mp hx
        cases h)

omit [∀ i, DecidableEq (R i)] in
@[simp] theorem adjustedJoinDataEquiv_val (S : Finset D) (i₀ : I) (x : S) :
    (adjustedJoinDataEquiv (R := R) S i₀ x).val = Sum.inl x.val := rfl

omit [∀ i, DecidableEq (R i)] in
theorem card_adjustedJoinData (S : Finset D) (i₀ : I) :
    (labelFiber (adjustedJoinLabel (R := R) S i₀) none).card = S.card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr
    (adjustedJoinDataEquiv (R := R) S i₀)).symm

omit [Fintype D] [Fintype I] [∀ i, Fintype (R i)] in
theorem mem_embeddedData_dataEdge (B : KGraph k D) (s : Finset D) :
    s.image (Sum.inl : D → JoinVertex D R) ∈ (embeddedData B R).edges ↔ s ∈ B.edges := by
  change s.image (Sum.inl : D → JoinVertex D R) ∈
    B.edges.image (fun t => t.image (Sum.inl : D → JoinVertex D R)) ↔ s ∈ B.edges
  constructor
  · intro h
    obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp h
    exact (Finset.image_injective Sum.inl_injective hts) ▸ ht
  · intro h
    exact Finset.mem_image.mpr ⟨s, h, rfl⟩

theorem adjustedJoinDataGraph (B : KGraph k D) (S : Finset D) (i₀ : I) :
    ((embeddedData B R).induce (labelFiber (adjustedJoinLabel S i₀) none)).relabel
      (adjustedJoinDataEquiv S i₀).symm = B.induce S := by
  rw [induce_relabel_equiv]
  apply KGraph.ext
  ext s
  rw [mem_clone, mem_edges_induce]
  have him : s.image (fun x => (adjustedJoinDataEquiv (R := R) S i₀ x).val) =
      (s.image Subtype.val).image (Sum.inl : D → JoinVertex D R) := by
    simp only [Finset.image_image, Function.comp_def, adjustedJoinDataEquiv_val]
  rw [him, mem_embeddedData_dataEdge]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    simpa only [Finset.card_image_of_injective _ Subtype.val_injective]
      using B.uniform _ h

def adjustedJoinVertexEquiv (S : Finset D) (i₀ : I) :
    JoinVertex S (adjustedJoinRoots (R := R) S i₀) ≃ JoinVertex D R :=
  (joinDataEquiv (adjustedJoinDataEquiv S i₀)).trans
    (partitionVertexEquiv (adjustedJoinLabel S i₀))

/-- The reassigned graph is a genuine canonical join of the actual induced
data graph, with every excess data vertex now in a root class. -/
theorem canonicalJoin_adjustedJoinVertexEquiv (B : KGraph k D) (S : Finset D) (i₀ : I) :
    (canonicalJoin (B.induce S) (adjustedJoinRoots (R := R) S i₀)).relabel
      (adjustedJoinVertexEquiv S i₀) = adjustedJoin (R := R) B S i₀ := by
  have hdata : (B.induce S).relabel (adjustedJoinDataEquiv (R := R) S i₀) =
      (embeddedData B R).induce (labelFiber (adjustedJoinLabel S i₀) none) := by
    rw [← adjustedJoinDataGraph (R := R) B S i₀]
    exact relabel_inverse_equiv _ (adjustedJoinDataEquiv S i₀).symm
  unfold adjustedJoinVertexEquiv
  rw [← relabel_comp_equiv, ← canonicalJoin_relabel_data, hdata,
    canonicalJoin_partitionVertexEquiv, partitionJoinOn_induce]
  rfl

omit [∀ i, DecidableEq (R i)] in
theorem card_adjustedJoinVertex (S : Finset D) (i₀ : I) :
    Fintype.card (JoinVertex S (adjustedJoinRoots (R := R) S i₀)) =
      Fintype.card (JoinVertex D R) :=
  Fintype.card_congr (adjustedJoinVertexEquiv S i₀)

omit [∀ i, DecidableEq (R i)] in
theorem card_root_le_adjustedJoinRoots (S : Finset D) (i₀ i : I) :
    Fintype.card (R i) ≤ Fintype.card (adjustedJoinRoots (R := R) S i₀ i) := by
  let f : R i → adjustedJoinRoots (R := R) S i₀ i := fun x =>
    ⟨Sum.inr ⟨i, x⟩, (mem_labelFiber _ _ _).mpr rfl⟩
  apply Fintype.card_le_of_injective f
  intro x y hxy
  exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr_injective (congrArg Subtype.val hxy))).2

omit [∀ i, DecidableEq (R i)] in
theorem card_adjustedJoinRoots_le (S : Finset D) (i₀ i : I) :
    (Fintype.card (adjustedJoinRoots (R := R) S i₀ i) : ℝ) ≤
      Fintype.card (R i) + (Fintype.card D - S.card : ℕ) := by
  have hcard := card_adjustedJoinVertex (R := R) S i₀
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe] at hcard
  have hS : S.card ≤ Fintype.card D := Finset.card_le_univ S
  have hsum : (∑ j, ((Fintype.card (adjustedJoinRoots (R := R) S i₀ j) : ℝ) -
      Fintype.card (R j))) = (Fintype.card D - S.card : ℕ) := by
    rw [Finset.sum_sub_distrib, Nat.cast_sub hS]
    have hc : (S.card : ℝ) + ∑ j, (Fintype.card (adjustedJoinRoots (R := R) S i₀ j) : ℝ) =
        Fintype.card D + ∑ j, (Fintype.card (R j) : ℝ) := by
      norm_cast
      simpa only [Fintype.card_coe] using hcard
    linarith only [hc]
  have hi := Finset.single_le_sum (f := fun j =>
    (Fintype.card (adjustedJoinRoots (R := R) S i₀ j) : ℝ) - Fintype.card (R j))
    (fun j _ => sub_nonneg.mpr (by exact_mod_cast card_root_le_adjustedJoinRoots (R := R) S i₀ j))
    (Finset.mem_univ i)
  rw [hsum] at hi
  linarith only [hi]

/-- Deleting excess data changes at most the fraction of tuples meeting
one of the vertices that was reassigned to a root class. -/
theorem labeledEditDistance_adjustedJoin_le [Nonempty D]
    (B : KGraph k D) (S : Finset D) (i₀ : I) (hk : 0 < k) :
    labeledEditDistance (canonicalJoin B R) (adjustedJoin (R := R) B S i₀) ≤
      (k : ℝ) / Fintype.card (JoinVertex D R) * (Fintype.card D - S.card : ℕ) := by
  let A : Finset (JoinVertex D R) := (Finset.univ \ S).image Sum.inl
  have hlabel : ∀ x, x ∉ A → joinRootLabel x = adjustedJoinLabel (R := R) S i₀ x := by
    intro x hx
    rcases x with x | x
    · have hxS : x ∈ S := by
        simpa only [A, Finset.mem_image, Sum.inl.injEq, exists_eq_right,
          Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using hx
      simp only [joinRootLabel, adjustedJoinLabel, ite_eq_left hxS]
    · rfl
  have hA : A.card = Fintype.card D - S.card := by
    simp only [A, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have h := labeledEditDistance_partitionJoin_le joinRootLabel (adjustedJoinLabel S i₀)
    (embeddedData B R) (embeddedData B R) A hlabel hk
  rw [← canonicalJoin_eq_partitionJoin B] at h
  simpa only [labeledEditDistance, edgeDisagreement_self, Nat.cast_zero, mul_zero,
    zero_add, hA, adjustedJoin] using h

theorem editDistance_adjustedJoin_le [Nonempty D]
    (B : KGraph k D) (S : Finset D) (i₀ : I) (hk : 0 < k) :
    editDistance (canonicalJoin B R) (adjustedJoin (R := R) B S i₀) ≤
      (k : ℝ) / Fintype.card (JoinVertex D R) * (Fintype.card D - S.card : ℕ) :=
  (editDistance_le_labeled _ _).trans (labeledEditDistance_adjustedJoin_le B S i₀ hk)

end SingletonTransfer.KGraph
