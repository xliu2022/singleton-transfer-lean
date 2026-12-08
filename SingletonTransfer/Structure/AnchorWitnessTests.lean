module

public import SingletonTransfer.Structure.AnchorSelection
public import SingletonTransfer.Structure.ThresholdLocalTests
public import SingletonTransfer.Structure.HypergraphonJoinPairGap
public import SingletonTransfer.Structure.HypergraphonJoinCoordinates

/-!
# The anchor witness as an actual finite sampling test

The test samples `q` anchors and `q` witnesses, with replacement.  In a
canonical kernel join it is precisely the event that the anchors occupy all
root classes and each witness has the matching root label.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph Hypergraphon MeasureTheory Filter
open scoped BigOperators Topology unitInterval
attribute [local instance] Classical.propDecidable

variable {r q N : ℕ}

abbrev Vertex (q : ℕ) := Fin q ⊕ Fin q
abbrev OrderedPair (q : ℕ) := {ij : Fin q × Fin q // ij.1 < ij.2}
abbrev PairIndex (q : ℕ) := Fin q ⊕ OrderedPair q

def pairEndpoints (q : ℕ) : PairIndex q → MomentAttachment.Pair (Vertex q)
  | Sum.inl i => ⟨(Sum.inl i, Sum.inr i), Sum.inl_ne_inr⟩
  | Sum.inr p => ⟨(Sum.inl p.val.1, Sum.inl p.val.2),
      fun h => (ne_of_lt p.property) (Sum.inl.inj h)⟩

def Truth (bits : PairIndex q → Bool) : Prop :=
  (∀ i, bits (Sum.inl i) = true) ∧ ∀ p, bits (Sum.inr p) = false

def test (r q : ℕ) (bits : (KGraph.empty (r + 3) (Vertex q)).edges ⊕ PairIndex q → Bool) : ℝ :=
  if Truth (fun p => bits (Sum.inr p)) then 1 else 0

theorem truth_finite (G : KGraph (r + 3) (Fin N)) (θ : ℝ) (f : Vertex q → Fin N) :
    Truth (fun p => finiteThresholdBits (KGraph.empty (r + 3) (Vertex q))
      (pairEndpoints q) G θ f (Sum.inr p)) ↔
        AnchorWitness G θ (fun i => f (Sum.inl i)) (fun i => f (Sum.inr i)) := by
  simp only [Truth, finiteThresholdBits, pairEndpoints, AnchorWitness]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨fun i => of_decide_eq_true (h i), fun i j hij =>
      le_of_not_gt (of_decide_eq_false (hp ⟨(i, j), hij⟩))⟩
  · rintro ⟨h, hp⟩
    exact ⟨fun i => decide_eq_true (h i), fun p =>
      decide_eq_false (not_lt.mpr (hp p.val.1 p.val.2 p.property))⟩

theorem finiteLocalTest_eq_witnessProbability (G : KGraph (r + 3) (Fin N)) (θ : ℝ) :
    finiteLocalTest (KGraph.empty (r + 3) (Vertex q)) (pairEndpoints q) G θ (test r q) =
      anchorWitnessProbability (q := q) G θ := by
  have ht (f : Vertex q → Fin N) : test r q
      (finiteThresholdBits (KGraph.empty (r + 3) (Vertex q)) (pairEndpoints q) G θ f) =
      if AnchorWitness G θ (fun i => f (Sum.inl i)) (fun i => f (Sum.inr i)) then 1 else 0 := by
    simp only [test, truth_finite]
  have hs : (∑ f : Vertex q → Fin N,
      if AnchorWitness G θ (fun i => f (Sum.inl i)) (fun i => f (Sum.inr i)) then (1 : ℝ) else 0) =
      ((anchorWitnesses (q := q) G θ).card : ℝ) := by
    calc
      _ = ∑ p : (Fin q → Fin N) × (Fin q → Fin N),
          if AnchorWitness G θ p.1 p.2 then (1 : ℝ) else 0 :=
        (Equiv.sumArrowEquivProdArrow (Fin q) (Fin q) (Fin N)).sum_comp _
      _ = _ := by simp only [anchorWitnesses, Finset.sum_boole]
  simp only [finiteLocalTest, ht, hs, Vertex, Fintype.card_sum, Fintype.card_fin,
    anchorWitnessProbability, two_mul]

def SameRoot (a b : JoinLabel q) : Prop := ∃ c : Fin q, a = Sum.inr c ∧ b = Sum.inr c

def LabelWitness (a u : Fin q → JoinLabel q) : Prop :=
  (∀ i, SameRoot (a i) (u i)) ∧ ∀ i j, i < j → ¬SameRoot (a i) (a j)

theorem labelWitness_iff (a u : Fin q → JoinLabel q) :
    LabelWitness a u ↔ ∃ perm : Equiv.Perm (Fin q),
      (∀ i, a i = Sum.inr (perm i)) ∧ ∀ i, u i = Sum.inr (perm i) := by
  constructor
  · rintro ⟨ha, hp⟩
    choose c hc hu using ha
    have hinj : Function.Injective c := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hp i j hlt ⟨c i, hc i, (hc j).trans (congrArg Sum.inr hij.symm)⟩
      · exact hp j i hgt ⟨c j, hc j, (hc i).trans (congrArg Sum.inr hij)⟩
    exact ⟨Equiv.ofBijective c ((Finite.injective_iff_bijective).mp hinj), hc, hu⟩
  · rintro ⟨perm, ha, hu⟩
    refine ⟨fun i => ⟨perm i, ha i, hu i⟩, ?_⟩
    intro i j hij
    rintro ⟨c, hi, hj⟩
    exact (ne_of_lt hij) (perm.injective (Sum.inr.inj ((ha i).symm.trans (hi.trans (hj.symm.trans (ha j))))))

def witnessLabels (perm : Equiv.Perm (Fin q)) : Vertex q → JoinLabel q :=
  Sum.elim (fun i => Sum.inr (perm i)) (fun i => Sum.inr (perm i))

theorem witnessLabels_injective : Function.Injective (witnessLabels (q := q)) := by
  intro perm other h
  apply Equiv.ext
  intro i
  exact Sum.inr.inj (congrFun h (Sum.inl i))

def witnessLabelPatterns (q : ℕ) : Finset (Vertex q → JoinLabel q) :=
  Finset.univ.filter (fun l => LabelWitness (fun i => l (Sum.inl i)) (fun i => l (Sum.inr i)))

theorem witnessLabelPatterns_eq_image (q : ℕ) :
    witnessLabelPatterns q = Finset.univ.image witnessLabels := by
  ext l
  simp only [witnessLabelPatterns, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, labelWitness_iff]
  constructor
  · rintro ⟨perm, ha, hu⟩
    refine ⟨perm, ?_⟩
    funext v
    cases v with
    | inl i => exact (ha i).symm
    | inr i => exact (hu i).symm
  · rintro ⟨perm, rfl⟩
    exact ⟨perm, fun _ => rfl, fun _ => rfl⟩

theorem card_witnessLabelPatterns (q : ℕ) : (witnessLabelPatterns q).card = q.factorial := by
  rw [witnessLabelPatterns_eq_image, Finset.card_image_of_injective _ witnessLabels_injective,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem witnessLabel_weight (b w : ℝ) (l : Vertex q → JoinLabel q)
    (hl : l ∈ witnessLabelPatterns q) :
    (∏ v, kernelJoinLabelWeight q b w (l v)) = w ^ (2 * q) := by
  obtain ⟨perm, _, rfl⟩ := Finset.mem_image.mp ((witnessLabelPatterns_eq_image q) ▸ hl)
  simp only [witnessLabels, kernelJoinLabelWeight, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_add, two_mul]

/-- The exact finite label probability in the manuscript. -/
theorem sum_witnessLabel_weights (b w : ℝ) :
    (∑ l : Vertex q → JoinLabel q, (∏ v, kernelJoinLabelWeight q b w (l v)) *
      (if LabelWitness (fun i => l (Sum.inl i)) (fun i => l (Sum.inr i)) then (1 : ℝ) else 0)) =
      (q.factorial : ℝ) * w ^ (2 * q) := by
  calc
    _ = ∑ l ∈ witnessLabelPatterns q, ∏ v, kernelJoinLabelWeight q b w (l v) := by
      rw [witnessLabelPatterns, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro l _
      split <;> simp_all
    _ = ∑ _l ∈ witnessLabelPatterns q, w ^ (2 * q) := by
      apply Finset.sum_congr rfl
      intro l hl
      exact witnessLabel_weight b w l hl
    _ = _ := by rw [Finset.sum_const, card_witnessLabelPatterns, nsmul_eq_mul]

end SingletonTransfer.Structure.AnchorWitnessSampling
