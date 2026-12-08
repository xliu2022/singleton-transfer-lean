module

public import SingletonTransfer.Structure.JoinLabelMatching
public import SingletonTransfer.Structure.JoinPartitionTransport
public import SingletonTransfer.Structure.JoinReverseEdit

/-!
# Comparing joins with different root class orders

The data order is held fixed.  Root vertices are matched class by class;
only the surplus vertices can change their label.  The resulting edit
error is at most `r/N` times the sum of the positive class-size differences.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v w z t

theorem card_labelFiber_comp {V : Type u} {W : Type v} {I : Type w}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [DecidableEq I]
    (l : W → I) (e : V ≃ W) (i : I) :
    (labelFiber (l ∘ e) i).card = (labelFiber l i).card := by
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    exact (mem_labelFiber l i _).mpr ((mem_labelFiber (l ∘ e) i x).mp hx)
  · exact fun x _ y _ h => e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simpa only [mem_labelFiber, Function.comp_apply, Equiv.apply_symm_apply] using hy

theorem card_labelFiber_sigma {I : Type u} {R : I → Type v}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] (i : I) :
    (labelFiber (fun x : Σ i, R i => x.1) i).card = Fintype.card (R i) := by
  have h : (Finset.univ : Finset (R i)).card =
      (labelFiber (fun x : Σ i, R i => x.1) i).card := by
    apply Finset.card_bij (fun x _ => Sigma.mk i x)
    · intro x _
      exact (mem_labelFiber _ _ _).mpr rfl
    · intro x _ y _ hxy
      exact eq_of_heq (Sigma.mk.inj_iff.mp hxy).2
    · rintro ⟨j, y⟩ hy
      have hj : j = i := (mem_labelFiber _ _ _).mp hy
      subst j
      exact ⟨y, Finset.mem_univ _, rfl⟩
  simpa only [Finset.card_univ] using h.symm

variable {k : ℕ} {D : Type u} {I : Type v} {R : I → Type w} {S : I → Type z}
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

theorem exists_rootEquiv_match (e₀ : (Σ i, S i) ≃ (Σ i, R i)) :
    ∃ e : (Σ i, S i) ≃ (Σ i, R i),
      (Finset.univ.filter (fun x : Σ i, R i => x.1 ≠ (e.symm x).1)).card ≤
        ∑ i, (Fintype.card (R i) - Fintype.card (S i)) := by
  obtain ⟨p, _, hp⟩ := exists_perm_match_labels
    (fun x : Σ i, R i => x.1) ((fun y : Σ i, S i => y.1) ∘ e₀.symm)
  refine ⟨e₀.trans p.symm, ?_⟩
  convert hp using 1
  · rfl
  · simp only [card_labelFiber_comp, card_labelFiber_sigma]

theorem exists_labeledEditDistance_change_roots [Nonempty D]
    (B : KGraph k D) (hk : 0 < k) (e₀ : (Σ i, S i) ≃ (Σ i, R i)) :
    ∃ e : (Σ i, S i) ≃ (Σ i, R i),
      labeledEditDistance (canonicalJoin B R)
          ((canonicalJoin B S).relabel (Equiv.sumCongr (Equiv.refl D) e)) ≤
        (k : ℝ) / Fintype.card (JoinVertex D R) *
          ∑ i, (Fintype.card (R i) - Fintype.card (S i)) := by
  obtain ⟨e, he⟩ := exists_rootEquiv_match e₀
  let E : JoinVertex D S ≃ JoinVertex D R := Equiv.sumCongr (Equiv.refl D) e
  let T := Finset.univ.filter (fun x : Σ i, R i => x.1 ≠ (e.symm x).1)
  let A : Finset (JoinVertex D R) := T.image Sum.inr
  let label' : JoinVertex D R → Option I := (joinRootLabel : JoinVertex D S → Option I) ∘ E.symm
  have hlabel : ∀ x, x ∉ A → joinRootLabel x = label' x := by
    intro x hx
    rcases x with x | x
    · rfl
    · have hsame : x.1 = (e.symm x).1 := by
        simpa only [A, T, Finset.mem_image, Sum.inr.injEq,
          exists_eq_right, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hx
      exact congrArg some hsame
  have hgraph : (canonicalJoin B S).relabel E = partitionJoin label' (embeddedData B R) := by
    rw [canonicalJoin_eq_partitionJoin, ← partitionJoin_relabel,
      embeddedData_relabel, relabel_refl_equiv]
  have hpart := labeledEditDistance_partitionJoin_le joinRootLabel label'
    (embeddedData B R) (embeddedData B R) A hlabel hk
  have hself : labeledEditDistance (embeddedData B R) (embeddedData B R) = 0 := by
    simp [labeledEditDistance]
  rw [hself, zero_add, ← canonicalJoin_eq_partitionJoin B, ← hgraph] at hpart
  have hA : A.card ≤ ∑ i, (Fintype.card (R i) - Fintype.card (S i)) := by
    simpa only [A, Finset.card_image_of_injective _ Sum.inr_injective] using he
  refine ⟨e, hpart.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA) (by positivity)

/-- The estimate is independent of the initial identification of the
two vertex sets, because normalized edit distance optimizes over all permutations. -/
theorem editDistance_change_roots_le [Nonempty D] (B : KGraph k D) (hk : 0 < k)
    (e₀ : JoinVertex D S ≃ JoinVertex D R) :
    editDistance (canonicalJoin B R) ((canonicalJoin B S).relabel e₀) ≤
      (k : ℝ) / Fintype.card (JoinVertex D R) *
        ∑ i, (Fintype.card (R i) - Fintype.card (S i)) := by
  have hc : Fintype.card (Σ i, S i) = Fintype.card (Σ i, R i) := by
    have h := Fintype.card_congr e₀
    simp only [Fintype.card_sum] at h
    omega
  obtain ⟨e, he⟩ := exists_labeledEditDistance_change_roots B hk (Fintype.equivOfCardEq hc)
  let E : JoinVertex D S ≃ JoinVertex D R := Equiv.sumCongr (Equiv.refl D) e
  let p : Equiv.Perm (JoinVertex D R) := e₀.symm.trans E
  have hrelabel : ((canonicalJoin B S).relabel e₀).relabel p = (canonicalJoin B S).relabel E := by
    rw [relabel_comp_equiv]
    congr 1
    ext x
    simp [p]
  exact (editDistance_le _ _ p).trans (by simpa only [hrelabel] using he)

theorem editDistance_canonicalJoin_le_with_root_error [Nonempty D]
    (B C : KGraph k D) (hk : 0 < k) (e : JoinVertex D S ≃ JoinVertex D R) :
    editDistance (canonicalJoin B R) ((canonicalJoin C S).relabel e) ≤
      ((Fintype.card D : ℝ) / Fintype.card (JoinVertex D R)) ^ k * editDistance B C +
        (k : ℝ) / Fintype.card (JoinVertex D R) *
          ∑ i, (Fintype.card (R i) - Fintype.card (S i)) :=
  (editDistance_triangle _ (canonicalJoin C R) _).trans
    (add_le_add (editDistance_canonicalJoin_le B C) (editDistance_change_roots_le C hk e))

/-- The reverse finite inequality remains valid when the root class orders
differ, with an explicit error for matching their surplus vertices. -/
theorem editDistance_data_le_canonicalJoin_with_root_error [Nonempty D]
    {m : ℕ} (B C : KGraph (m + 2) D) (hm : 0 < m) (hq : m + 2 ≤ Fintype.card I)
    (M : ℕ) (hMpos : 1 < M) (hM : ∀ i, M ≤ Fintype.card (R i))
    (e : JoinVertex D S ≃ JoinVertex D R) :
    let N : ℝ := Fintype.card (JoinVertex D R)
    let d : ℝ := Fintype.card D
    let δ : ℝ := ((Fintype.card I - 2).descFactorial m : ℝ) * ((M : ℝ) / N) ^ m
    editDistance B C ≤
      ((N / d) ^ (m + 2) + (m + 2 : ℕ) * N ^ 2 / (δ * (M - 1 : ℕ) * d)) *
        (editDistance (canonicalJoin B R) ((canonicalJoin C S).relabel e) +
          (m + 2 : ℕ) / N * ∑ i, (Fintype.card (R i) - Fintype.card (S i))) := by
  dsimp only
  have hbase := editDistance_data_le_canonicalJoin B C hm hq M hMpos hM
  dsimp only at hbase
  have hroot := editDistance_change_roots_le C (by omega : 0 < m + 2) e
  rw [editDistance_comm] at hroot
  have hjoin := (editDistance_triangle (canonicalJoin B R)
    ((canonicalJoin C S).relabel e) (canonicalJoin C R)).trans (add_le_add le_rfl hroot)
  exact hbase.trans (mul_le_mul_of_nonneg_left hjoin (by positivity))

end SingletonTransfer.KGraph
