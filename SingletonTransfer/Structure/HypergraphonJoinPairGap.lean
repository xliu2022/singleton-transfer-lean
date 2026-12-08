module

public import SingletonTransfer.Structure.HypergraphonJoin
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The uniform positive conditional-pair gap of the actual kernel join -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Palette Function Set
open scoped unitInterval ENNReal BigOperators

universe u
variable {q m : ℕ} {Ω : Type u} [MeasurableSpace Ω]

attribute [local instance] Classical.propDecidable

def kernelJoinAvailableRoots (a b : JoinLabel q) : Finset (Fin q) :=
  Finset.univ.filter (fun r => Sum.inr r ≠ a ∧ Sum.inr r ≠ b)

omit [MeasurableSpace Ω] in
theorem mem_kernelJoinAvailableRoots (a b : JoinLabel q) (r : Fin q) :
    r ∈ kernelJoinAvailableRoots a b ↔ Sum.inr r ≠ a ∧ Sum.inr r ≠ b := by
  simp [kernelJoinAvailableRoots]

omit [MeasurableSpace Ω] in
theorem card_kernelJoinAvailableRoots (a b : JoinLabel q) :
    q - 2 ≤ (kernelJoinAvailableRoots a b).card := by
  let bad (l : JoinLabel q) := Finset.univ.filter (fun r : Fin q => Sum.inr r = l)
  have hbad (l : JoinLabel q) : (bad l).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Sum.inr.inj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have he : kernelJoinAvailableRoots a b = Finset.univ \ (bad a ∪ bad b) := by
    ext r
    simp [kernelJoinAvailableRoots, bad]
  have hc := Finset.card_union_le (bad a) (bad b)
  have ha := hbad a
  have hb := hbad b
  rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  omega

omit [MeasurableSpace Ω] in
theorem distinctRoots_pair_root_completion (a b : JoinLabel q)
    (hpair : ¬∃ r, a = Sum.inr r ∧ b = Sum.inr r)
    (f : Fin m ↪ kernelJoinAvailableRoots a b) :
    DistinctRoots (Fin.cons a (Fin.cons b (fun j => Sum.inr (f j).val))) := by
  have ha (j : Fin m) : Sum.inr (f j).val ≠ a :=
    ((mem_kernelJoinAvailableRoots a b _).mp (f j).property).1
  have hb (j : Fin m) : Sum.inr (f j).val ≠ b :=
    ((mem_kernelJoinAvailableRoots a b _).mp (f j).property).2
  intro i j r hi hj
  revert hi
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · intro hi
    revert hj
    refine Fin.cases (fun _ => rfl) (fun j => Fin.cases ?_ (fun j => ?_) j) j
    · intro hj
      exact (hpair ⟨r, hi, hj⟩).elim
    · intro hj
      exact (ha j (hj.trans hi.symm)).elim
  · intro hi
    revert hj
    refine Fin.cases ?_ (fun j => Fin.cases (fun _ => rfl) (fun j => ?_) j) j
    · intro hj
      exact (hpair ⟨r, hj, hi⟩).elim
    · intro hj
      exact (hb j (hj.trans hi.symm)).elim
  · intro hi
    revert hj
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
    · intro hj
      exact (ha i (hi.trans hj.symm)).elim
    · intro hj
      exact (hb i (hi.trans hj.symm)).elim
    · intro hj
      have hij : i = j := f.injective (Subtype.ext (Sum.inr.inj (hi.trans hj.symm)))
      exact congrArg (fun j : Fin m => j.succ.succ) hij

/-- A root-only completion event, with all latent data and proper-face coordinates unrestricted. -/
def kernelJoinCompletionEvent (A : Finset (Fin q)) (f : Fin m ↪ A) :
    Set (PairCompletion m (KernelJoinVertex q Ω)) :=
  (Set.univ.pi fun j : Fin m => (Set.univ : Set Ω) ×ˢ {Sum.inr (f j).val}) ×ˢ Set.univ

omit [MeasurableSpace Ω] in
theorem mem_kernelJoinCompletionEvent (A : Finset (Fin q)) (f : Fin m ↪ A)
    (z : PairCompletion m (KernelJoinVertex q Ω)) :
    z ∈ kernelJoinCompletionEvent A f ↔ ∀ j, (z.1 j).2 = Sum.inr (f j).val := by
  simp [kernelJoinCompletionEvent]

theorem measurableSet_kernelJoinCompletionEvent (A : Finset (Fin q)) (f : Fin m ↪ A) :
    MeasurableSet (kernelJoinCompletionEvent (Ω := Ω) A f) :=
  (MeasurableSet.univ_pi (fun _ => MeasurableSet.univ.prod (measurableSet_singleton _))).prod
    MeasurableSet.univ

omit [MeasurableSpace Ω] in
theorem kernelJoinCompletionEvent_disjoint (A : Finset (Fin q)) :
    Pairwise (fun f g : Fin m ↪ A =>
      Disjoint (kernelJoinCompletionEvent (Ω := Ω) A f) (kernelJoinCompletionEvent A g)) := by
  intro f g hfg
  apply Set.disjoint_left.mpr
  intro z hf hg
  apply hfg
  apply Function.Embedding.ext
  intro j
  exact Subtype.ext (Sum.inr.inj (((mem_kernelJoinCompletionEvent A f z).mp hf j).symm.trans
    ((mem_kernelJoinCompletionEvent A g z).mp hg j)))

theorem measure_kernelJoinCompletionEvent (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b w : ℝ) [IsProbabilityMeasure (kernelJoinLabelMeasure q b w)]
    (A : Finset (Fin q)) (f : Fin m ↪ A) :
    pairCompletionMeasure (kernelJoinMeasure μ q b w) (kernelJoinCompletionEvent A f) =
      (ENNReal.ofReal w)^m := by
  simp only [pairCompletionMeasure, kernelJoinCompletionEvent, Measure.prod_prod,
    measure_univ, mul_one, Measure.pi_pi, kernelJoinMeasure,
    kernelJoinLabelMeasure_singleton, kernelJoinLabelWeight, Sum.elim_inr,
    one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem measure_iUnion_kernelJoinCompletionEvent (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b w : ℝ) [IsProbabilityMeasure (kernelJoinLabelMeasure q b w)] (hw : 0 ≤ w)
    (A : Finset (Fin q)) :
    (pairCompletionMeasure (kernelJoinMeasure μ q b w)).real
      (⋃ f : Fin m ↪ A, kernelJoinCompletionEvent A f) =
      (A.card.descFactorial m : ℝ) * w^m := by
  rw [measureReal_def, measure_iUnion (kernelJoinCompletionEvent_disjoint A)
    (measurableSet_kernelJoinCompletionEvent A), tsum_fintype]
  simp only [measure_kernelJoinCompletionEvent, Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal hw]

/-- Every allowed root-only completion supplies an edge of value one, for every shared coordinate. -/
theorem kernelJoin_value_eq_one_on_completion {n : ℕ} (W : Hypergraphon (n+3) Ω)
    (x y : KernelJoinVertex q Ω)
    (hpair : ¬∃ r, x.2 = Sum.inr r ∧ y.2 = Sum.inr r)
    (f : Fin (n+1) ↪ kernelJoinAvailableRoots x.2 y.2)
    (z : PairCompletion (n+1) (KernelJoinVertex q Ω))
    (hz : z ∈ kernelJoinCompletionEvent (kernelJoinAvailableRoots x.2 y.2) f) (u : I) :
    (W.kernelJoin q).value (pairCoordinates x y (overwritePairCoordinate u z)) = 1 := by
  have hlabels : kernelJoinLabels (pairCoordinates x y (overwritePairCoordinate u z)) =
      Fin.cons x.2 (Fin.cons y.2 (fun j => Sum.inr (f j).val)) := by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun j => ?_) j) i
    exact (mem_kernelJoinCompletionEvent _ f z).mp hz j
  apply W.kernelJoin_value_of_mixed
  · rw [hlabels]
    exact ⟨(0 : Fin (n+1)).succ.succ, (f 0).val, rfl⟩
  · rw [hlabels]
    exact distinctRoots_pair_root_completion x.2 y.2 hpair f

/-- The actual conditional-pair density has the paper's uniform gap at every pair outside
one root class. This includes two data vertices, even if their latent coordinates coincide. -/
theorem kernelJoin_conditionalPairDensity_gap {n : ℕ} (W : Hypergraphon (n+3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ)
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1)
    (x y : KernelJoinVertex q Ω)
    (hpair : ¬∃ r, x.2 = Sum.inr r ∧ y.2 = Sum.inr r) (u : I) :
    ((q-2).descFactorial (n+1) : ℝ) * w^(n+1) ≤
      (W.kernelJoin q).conditionalPairDensity (kernelJoinMeasure μ q b w) x y u := by
  let _ := kernelJoinLabelMeasure_probability b w hb hw hmass
  let A := kernelJoinAvailableRoots x.2 y.2
  let E : Set (PairCompletion (n+1) (KernelJoinVertex q Ω)) :=
    ⋃ f : Fin (n+1) ↪ A, kernelJoinCompletionEvent A f
  have hE : MeasurableSet E := MeasurableSet.iUnion (measurableSet_kernelJoinCompletionEvent A)
  have hI : Integrable (E.indicator (fun _ => (1 : ℝ)))
      (pairCompletionMeasure (kernelJoinMeasure μ q b w)) :=
    (integrable_const (1 : ℝ)).indicator hE
  have hle : ∀ z : PairCompletion (n+1) (KernelJoinVertex q Ω),
      E.indicator (fun _ => (1 : ℝ)) z ≤
        (W.kernelJoin q).value (pairCoordinates x y (overwritePairCoordinate u z)) := by
    intro z
    by_cases hz : z ∈ E
    · obtain ⟨f, hf⟩ := mem_iUnion.mp hz
      rw [Set.indicator_of_mem hz, W.kernelJoin_value_eq_one_on_completion x y hpair f z hf u]
    · rw [Set.indicator_of_notMem hz]
      exact (W.kernelJoin q).nonneg _
  have h := integral_mono hI
    ((W.kernelJoin q).integrable_conditionalPairCompletion (kernelJoinMeasure μ q b w) x y u) hle
  rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
    measure_iUnion_kernelJoinCompletionEvent μ b w hw A] at h
  have hc : ((q-2).descFactorial (n+1) : ℝ) ≤ (A.card.descFactorial (n+1) : ℝ) := by
    exact_mod_cast Nat.descFactorial_le (n+1) (card_kernelJoinAvailableRoots x.2 y.2)
  exact (mul_le_mul_of_nonneg_right hc (pow_nonneg hw _)).trans h

omit [MeasurableSpace Ω] in
theorem kernelJoin_pairGap_pos {n : ℕ} (hq : n+3 ≤ q) {w : ℝ} (hw : 0 < w) :
    0 < ((q-2).descFactorial (n+1) : ℝ) * w^(n+1) :=
  mul_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))) (pow_pos hw _)

/-- The same-root relation is exactly the fixed low-pair-degree test in every actual kernel join. -/
theorem kernelJoin_conditionalPairDensity_lt_half_iff {n : ℕ} (W : Hypergraphon (n+3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ)
    (hb : 0 ≤ b) (hw : 0 < w) (hmass : b + (q : ℝ) * w = 1) (hq : n+3 ≤ q)
    (x y : KernelJoinVertex q Ω) (u : I) :
    (W.kernelJoin q).conditionalPairDensity (kernelJoinMeasure μ q b w) x y u <
        (((q-2).descFactorial (n+1) : ℝ) * w^(n+1)) / 2 ↔
      ∃ r, x.2 = Sum.inr r ∧ y.2 = Sum.inr r := by
  have hκ := kernelJoin_pairGap_pos hq hw
  constructor
  · intro h
    by_contra hn
    have hlow := W.kernelJoin_conditionalPairDensity_gap μ b w hb hw.le hmass x y hn u
    linarith only [hκ, h, hlow]
  · rintro ⟨r, hx, hy⟩
    rw [W.kernelJoin_conditionalPairDensity_same_root μ b w x y r hx hy u]
    exact half_pos hκ

/-- The limiting conditional degrees avoid the entire open interval between zero and the gap. -/
theorem kernelJoin_conditionalPairDensity_zero_or_ge {n : ℕ} (W : Hypergraphon (n+3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ)
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1)
    (x y : KernelJoinVertex q Ω) (u : I) :
    (W.kernelJoin q).conditionalPairDensity (kernelJoinMeasure μ q b w) x y u = 0 ∨
      ((q-2).descFactorial (n+1) : ℝ) * w^(n+1) ≤
        (W.kernelJoin q).conditionalPairDensity (kernelJoinMeasure μ q b w) x y u := by
  by_cases h : ∃ r, x.2 = Sum.inr r ∧ y.2 = Sum.inr r
  · obtain ⟨r, hx, hy⟩ := h
    exact Or.inl (W.kernelJoin_conditionalPairDensity_same_root μ b w x y r hx hy u)
  · exact Or.inr (W.kernelJoin_conditionalPairDensity_gap μ b w hb hw hmass x y h u)

end SingletonTransfer.Structure.Hypergraphon
