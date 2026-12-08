module

public import SingletonTransfer.Structure.JoinCompletions
public import SingletonTransfer.Structure.EditRootRecovery

/-!
# The pair-degree gap of an actual canonical join

Pairs within one root class have degree zero.  Every other distinct pair
has at least all completions using distinct, unoccupied root classes.
The resulting finite gap is `(q-2)_{r-2} * (M/N)^(r-2)` when every root
class has at least `M` vertices.  Thus the separation hypothesis used by
the data recovery lemma is proved for the constructed graph itself.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

universe u v w
variable {k m : ℕ} {D : Type u} {I : Type v} {R : I → Type w}
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

theorem canonicalJoin_pairCodegree_zero (B : KGraph k D) (x y : JoinVertex D R)
    (hxy : x ≠ y) (hlabel : joinRootLabel x = joinRootLabel y)
    (hroot : joinRootLabel x ≠ none) :
    pairCodegree (canonicalJoin B R) x y = 0 := by
  rw [pairCodegree, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he, hx, hy, _⟩ := (mem_pairEdges _ x y e).mp he
  rcases Finset.mem_union.mp he with hdata | hcross
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hdata
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact hroot rfl
  · exact hxy (((mem_joinCrossEdges e).mp hcross).2.2 x hx y hy hlabel hroot)

theorem canonicalJoin_normalizedPairDegree_lower (B : KGraph (m + 2) D)
    (x y : JoinVertex D R) (hxy : x ≠ y) (hm : 0 < m)
    (hpair : joinRootLabel x = joinRootLabel y → joinRootLabel x = none)
    (M : ℕ) (hM : ∀ i, M ≤ Fintype.card (R i)) :
    ((Fintype.card I - 2).descFactorial m : ℝ) *
        ((M : ℝ) / Fintype.card (JoinVertex D R)) ^ m ≤
      normalizedPairDegree (canonicalJoin B R) x y := by
  have hc : ((Fintype.card I - 2).descFactorial m : ℝ) * (M : ℝ) ^ m ≤
      (m.factorial : ℝ) * pairCodegree (canonicalJoin B R) x y := by
    exact_mod_cast canonicalJoin_pairCodegree_lower B x y hxy hm hpair M hM
  calc
    _ = (((Fintype.card I - 2).descFactorial m : ℝ) * (M : ℝ) ^ m) /
        (Fintype.card (JoinVertex D R) : ℝ) ^ m := by rw [div_pow]; ring
    _ ≤ ((m.factorial : ℝ) * pairCodegree (canonicalJoin B R) x y) /
        (Fintype.card (JoinVertex D R) : ℝ) ^ m :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by simp only [normalizedPairDegree, Nat.add_sub_cancel]; ring

/-- The actual join satisfies the finite positive pair-gap condition. -/
theorem canonicalJoin_hasPairDegreeGap (B : KGraph (m + 2) D) (hm : 0 < m)
    (M : ℕ) (hM : ∀ i, M ≤ Fintype.card (R i)) :
    HasPairDegreeGap (canonicalJoin B R) joinRootLabel
      (((Fintype.card I - 2).descFactorial m : ℝ) *
        ((M : ℝ) / Fintype.card (JoinVertex D R)) ^ m) := by
  constructor
  · intro x y hy
    obtain ⟨hxy, hlabel, hroot⟩ := (mem_rootRow joinRootLabel x y).mp hy
    simp only [normalizedPairDegree,
      canonicalJoin_pairCodegree_zero B x y hxy hlabel hroot, Nat.cast_zero, mul_zero]
  · intro x y hxy hnot
    apply canonicalJoin_normalizedPairDegree_lower B x y hxy hm ?_ M hM
    intro hlabel
    by_contra hroot
    exact hnot ((mem_rootRow joinRootLabel x y).mpr ⟨hxy, hlabel, hroot⟩)

theorem dataRegion_joinRootLabel :
    dataRegion (joinRootLabel : JoinVertex D R → Option I) =
      Finset.univ.image (Sum.inl : D → JoinVertex D R) := by
  ext x
  cases x <;> simp [joinRootLabel]

theorem card_dataRegion_joinRootLabel :
    (dataRegion (joinRootLabel : JoinVertex D R → Option I)).card = Fintype.card D := by
  rw [dataRegion_joinRootLabel, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_univ]

/-- Diagonal removal costs exactly one vertex in each nonempty root row. -/
theorem card_rootRow_joinRootLabel (i : I) (x : R i) :
    (rootRow (joinRootLabel : JoinVertex D R → Option I) (Sum.inr ⟨i, x⟩)).card =
      Fintype.card (R i) - 1 := by
  have hc : (Finset.univ.erase x).card =
      (rootRow (joinRootLabel : JoinVertex D R → Option I) (Sum.inr ⟨i, x⟩)).card := by
    apply Finset.card_bij (fun y _ => Sum.inr ⟨i, y⟩)
    · intro y hy
      have hyx := (Finset.mem_erase.mp hy).1
      apply (mem_rootRow _ _ _).mpr
      refine ⟨?_, rfl, Option.some_ne_none _⟩
      intro h
      exact hyx (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr_injective h)).2).symm
    · intro y _ z _ hyz
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr_injective hyz)).2
    · intro y hy
      obtain ⟨hxy, hlabel, _⟩ := (mem_rootRow _ _ _).mp hy
      rcases y with y | ⟨j, y⟩
      · exact (Option.some_ne_none _ hlabel).elim
      · have hij : i = j := Option.some.inj hlabel
        subst j
        refine ⟨y, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
        intro hyx
        subst y
        exact hxy rfl
  rw [← hc, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

theorem canonicalJoin_rootRow_lower (M : ℕ) (hM : ∀ i, M ≤ Fintype.card (R i))
    (x : JoinVertex D R) (hx : x ∉ dataRegion joinRootLabel) :
    M - 1 ≤ (rootRow joinRootLabel x).card := by
  rcases x with x | ⟨i, x⟩
  · exact (hx (by simp)).elim
  · rw [card_rootRow_joinRootLabel]
    exact Nat.sub_le_sub_right (hM i) 1

omit [DecidableEq D] [DecidableEq I] [∀ i, DecidableEq (R i)] in
theorem canonicalJoin_pairGap_pos [Nonempty D] (hmq : m + 2 ≤ Fintype.card I)
    {M : ℕ} (hM : 0 < M) :
    0 < ((Fintype.card I - 2).descFactorial m : ℝ) *
      ((M : ℝ) / Fintype.card (JoinVertex D R)) ^ m := by
  apply mul_pos
  · exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  · exact pow_pos (div_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr Fintype.card_pos)) m

end SingletonTransfer.KGraph
