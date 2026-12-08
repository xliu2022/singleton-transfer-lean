module

public import SingletonTransfer.Structure.JoinPairGap
public import SingletonTransfer.Structure.EditRelabel
public import SingletonTransfer.Structure.EditRestriction

/-!
# The finite reverse edit bound for canonical joins

The proof combines the actual root-completion gap, an optimal permutation
of the whole joins, recovery of the data regions, and a matching of their
intersection.  All errors are finite vertex-incidence counts.  In
particular, no structural closeness premise is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped symmDiff

universe u v w
variable {k m : ℕ} {D : Type u} {I : Type v} {R : I → Type w}
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

theorem canonicalJoin_clone_data (B : KGraph k D) :
    (canonicalJoin B R).clone (Sum.inl : D → JoinVertex D R) = B := by
  apply KGraph.ext
  ext s
  rw [mem_clone, mem_canonicalJoin_dataEdge]
  exact ⟨And.right, fun hs => ⟨B.uniform s hs, hs⟩⟩

theorem canonicalJoin_relabel_clone_data (C : KGraph k D)
    (e : Equiv.Perm (JoinVertex D R)) (f : Equiv.Perm D) :
    ((canonicalJoin C R).relabel e).clone (fun x => e (Sum.inl (f x))) =
      C.relabel f.symm := by
  apply KGraph.ext
  ext s
  have himage : s.image (fun x => e (Sum.inl (f x))) =
      ((s.image f).image (Sum.inl : D → JoinVertex D R)).image e := by
    simp only [Finset.image_image, Function.comp_def]
  rw [mem_clone, himage, mem_edges_relabel, mem_canonicalJoin_dataEdge,
    ← clone_equiv C f, mem_clone]

/-- Any comparison of whole joins controls the data edit distance, with
an explicit additional cost for the displaced data vertices. -/
theorem editDistance_data_le_labeled_join_add [Nonempty D]
    (B C : KGraph k D) (e : Equiv.Perm (JoinVertex D R)) (hk : 0 < k) :
    editDistance B C ≤
      ((Fintype.card (JoinVertex D R) : ℝ) / Fintype.card D) ^ k *
        labeledEditDistance (canonicalJoin B R) ((canonicalJoin C R).relabel e) +
      (k : ℝ) / Fintype.card D *
        (dataRegion (joinRootLabel : JoinVertex D R → Option I) ∆
          dataRegion (joinRootLabel ∘ e.symm)).card := by
  classical
  let g : D → JoinVertex D R := fun x => e (Sum.inl x)
  let A : Finset D := Finset.univ.filter (fun x => Sum.inl x ∉ Finset.univ.image g)
  obtain ⟨f, hf⟩ := exists_equiv_match_intersection
    (Sum.inl : D → JoinVertex D R) g Sum.inl_injective (e.injective.comp Sum.inl_injective)
  have hmatch (x : D) (hx : x ∉ A) : Sum.inl x = e (Sum.inl (f x)) := by
    exact (hf x (by simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      using hx)).symm
  have hclone := labeledEditDistance_clone_le (canonicalJoin B R) ((canonicalJoin C R).relabel e)
    (Sum.inl : D → JoinVertex D R) (fun x => e (Sum.inl (f x)))
    Sum.inl_injective A hmatch hk
  rw [canonicalJoin_clone_data, canonicalJoin_relabel_clone_data] at hclone
  have hgimage : Finset.univ.image g = dataRegion (joinRootLabel ∘ e.symm) := by
    rw [dataRegion_relabel, dataRegion_joinRootLabel, Finset.image_image]
    rfl
  have hA : A.card ≤
      (dataRegion (joinRootLabel : JoinVertex D R → Option I) ∆
        dataRegion (joinRootLabel ∘ e.symm)).card := by
    change (Finset.univ.filter (fun x => Sum.inl x ∉ Finset.univ.image g)).card ≤ _
    rw [card_outside_image _ _ Sum.inl_injective, ← dataRegion_joinRootLabel, hgimage]
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx))
  calc
    _ ≤ labeledEditDistance B (C.relabel f.symm) := editDistance_le B C f.symm
    _ ≤ _ := hclone.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hA) (by positivity)))

/-- Finite reverse inequality.  The `M-1` denominator is the exact root
row size lower bound after removing the diagonal.  As `M/N → w` and
`|D|/N → b`, the coefficient tends to the one in Lemma 4.3. -/
theorem editDistance_data_le_canonicalJoin [Nonempty D]
    (B C : KGraph (m + 2) D) (hm : 0 < m) (hq : m + 2 ≤ Fintype.card I)
    (M : ℕ) (hMpos : 1 < M) (hM : ∀ i, M ≤ Fintype.card (R i)) :
    let N : ℝ := Fintype.card (JoinVertex D R)
    let d : ℝ := Fintype.card D
    let δ : ℝ := ((Fintype.card I - 2).descFactorial m : ℝ) * ((M : ℝ) / N) ^ m
    editDistance B C ≤
      ((N / d) ^ (m + 2) + (m + 2 : ℕ) * N ^ 2 / (δ * (M - 1 : ℕ) * d)) *
        editDistance (canonicalJoin B R) (canonicalJoin C R) := by
  dsimp only
  let N : ℝ := Fintype.card (JoinVertex D R)
  let d : ℝ := Fintype.card D
  let δ : ℝ := ((Fintype.card I - 2).descFactorial m : ℝ) * ((M : ℝ) / N) ^ m
  have hδ : 0 < δ := canonicalJoin_pairGap_pos hq (by omega : 0 < M)
  have hrow : 0 < M - 1 := by omega
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨e, he⟩ := exists_optimal_editDistance (canonicalJoin B R) (canonicalJoin C R)
  have hgapB : HasPairDegreeGap (canonicalJoin B R) joinRootLabel δ :=
    canonicalJoin_hasPairDegreeGap B hm M hM
  have hgapC : HasPairDegreeGap ((canonicalJoin C R).relabel e) (joinRootLabel ∘ e.symm) δ :=
    (canonicalJoin_hasPairDegreeGap C hm M hM).relabel e
  have hrecovery := gap_mul_dataRegion_disagreement_le (canonicalJoin B R)
    ((canonicalJoin C R).relabel e) joinRootLabel (joinRootLabel ∘ e.symm)
    (M - 1) hδ.le (by omega) hgapB hgapC
    (canonicalJoin_rootRow_lower M hM)
    (rootRow_lower_relabel joinRootLabel e (M - 1) (canonicalJoin_rootRow_lower M hM))
  rw [he] at hrecovery
  have hA : ((dataRegion (joinRootLabel : JoinVertex D R → Option I) ∆
      dataRegion (joinRootLabel ∘ e.symm)).card : ℝ) ≤
      N ^ 2 / (δ * (M - 1 : ℕ)) * editDistance (canonicalJoin B R) (canonicalJoin C R) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos hδ (Nat.cast_pos.mpr hrow))).mpr
    convert hrecovery using 1; ring
  have hfirst := editDistance_data_le_labeled_join_add B C e (by omega)
  rw [he] at hfirst
  calc
    _ ≤ (N / d) ^ (m + 2) * editDistance (canonicalJoin B R) (canonicalJoin C R) +
        ((m + 2 : ℕ) : ℝ) / d *
          (N ^ 2 / (δ * (M - 1 : ℕ)) * editDistance (canonicalJoin B R) (canonicalJoin C R)) :=
      hfirst.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA (by positivity)))
    _ = _ := by ring

end SingletonTransfer.KGraph
