module

public import SingletonTransfer.Cherry.K5DenseLinks
public import SingletonTransfer.Cherry.K5HoleMass
public import SingletonTransfer.Cherry.K5OrderedCoordinates
public import SingletonTransfer.Ramsey.ProductFaces

/-!
# Large holes among prescribed links

In a five-clique-free completion-dense pair system, every sufficiently
large pair of disjoint index sets has prescribed-size subsets on which
all the selected links are holes. The bounds precede the alphabet,
probability law, pair system, and the prescribed transversal.

This is the weighted finite version of Lemma 4.3 of Berger--Piga--Reiher--
Rödl--Schacht, arXiv:2206.07354. The dense outcome of product Ramsey is
excluded by the explicit ten-edge construction in K5DenseLinks.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open WeightedKernel K5Averaging

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {X : Type v} [Fintype X]

def pairSetMass (A : PairSystem I X) (μ : X → ℝ) (Φ : PairSet I X)
    (i j k : I) : ℝ :=
  A.tripleMass μ i j k (Φ i j) (Φ i k) (Φ j k)

theorem pairSetMass_swap (A : PairSystem I X) (μ : X → ℝ) (Φ : PairSet I X)
    (i j k : I) : A.pairSetMass μ Φ i j k = A.pairSetMass μ Φ j i k := by
  unfold pairSetMass
  rw [A.tripleMass_swap, Φ.symmetric i j]

theorem pairSetMass_cycle (A : PairSystem I X) (μ : X → ℝ) (Φ : PairSet I X)
    (i j k : I) : A.pairSetMass μ Φ i j k = A.pairSetMass μ Φ j k i := by
  unfold pairSetMass
  rw [A.tripleMass_cycle, Φ.symmetric i j, Φ.symmetric i k]

theorem pairSetMass_prop_of_ordered [LinearOrder I]
    (A : PairSystem I X) (μ : X → ℝ) (Φ : PairSet I X)
    (K : Finset I) (P : ℝ → Prop)
    (h : ∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, i < j → j < k →
      P (A.pairSetMass μ Φ i j k))
    (i j k : I) (hi : i ∈ K) (hj : j ∈ K) (hk : k ∈ K)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    P (A.pairSetMass μ Φ i j k) := by
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
    · exact h i hi j hj k hk hij' hjk'
    · rcases lt_or_gt_of_ne hik with hik' | hki'
      · rw [A.pairSetMass_swap μ Φ i j k, A.pairSetMass_cycle μ Φ j i k]
        exact h i hi k hk j hj hik' hkj'
      · rw [A.pairSetMass_cycle μ Φ i j k, A.pairSetMass_cycle μ Φ j k i]
        exact h k hk i hi j hj hki' hij'
  · rcases lt_or_gt_of_ne hik with hik' | hki'
    · rw [A.pairSetMass_swap μ Φ i j k]
      exact h j hj i hi k hk hji' hik'
    · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
      · rw [A.pairSetMass_cycle μ Φ i j k]
        exact h j hj k hk i hi hjk' hki'
      · rw [A.pairSetMass_cycle μ Φ i j k, A.pairSetMass_swap μ Φ j k i]
        exact h k hk j hj i hi hkj' hji'

def facePairSetMass [LinearOrder I] (A : PairSystem I X) (μ : X → ℝ)
    (Φ : PairSet I X) (e : Face 3 I) : ℝ :=
  let f := e.val.orderEmbOfFin e.property
  A.pairSetMass μ Φ (f 0) (f 1) (f 2)

theorem facePairSetMass_indexTriple [LinearOrder I]
    (A : PairSystem I X) (μ : X → ℝ) (Φ : PairSet I X)
    (i j k : I) (hij : i < j) (hjk : j < k) :
    A.facePairSetMass μ Φ (indexTriple i j k hij.ne (hij.trans hjk).ne hjk.ne) =
      A.pairSetMass μ Φ i j k := by
  unfold facePairSetMass
  rw [K5Sampling.orderedTriple_enum i j k hij hjk]
  rfl

/-- The sizes required to find many wide link holes depend only on the
target index size, the density, and the hole error. -/
theorem exists_link_holes (t : ℕ) {d error : ℝ}
    (hd : 0 < d) (hdone : d ≤ 1) (herror : 0 < error) :
    ∃ N M : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (μ : X → ℝ), Palette.IsProbabilityWeight μ →
      ∀ (A : PairSystem I X) (K L : Finset I) (Q : I → I → X),
      N ≤ K.card → M ≤ L.card → Disjoint K L →
      A.CompletionDense μ d → A.FreeFive →
      ∃ K' L' : Finset I, K' ⊆ K ∧ L' ⊆ L ∧ K'.card = t ∧ L'.card = t ∧
        ∀ l ∈ L', A.Hole μ K' (A.link Q l) error d := by
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt (1 / error)
  let lsize := max t l₀
  have hlcast : (l₀ : ℝ) ≤ lsize := Nat.cast_le.mpr (Nat.le_max_right _ _)
  have hlbudget : 1 ≤ error * (lsize : ℝ) := by
    have hh := (div_lt_iff₀ herror).mp (hl₀.trans_le hlcast)
    linarith
  have hpower : 0 < d ^ (lsize ^ 2) := pow_pos hd _
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (3 / d ^ (lsize ^ 2))
  let ksize := max t k₀
  have hkcast : (k₀ : ℝ) ≤ ksize := Nat.cast_le.mpr (Nat.le_max_right _ _)
  have hkbudget : 3 ≤ d ^ (lsize ^ 2) * (ksize : ℝ) := by
    have hh := (div_lt_iff₀ hpower).mp (hk₀.trans_le hkcast)
    linarith
  obtain ⟨N, M, hRamsey⟩ :=
    Ramsey.exists_mono_product_subsets 3 1 ksize lsize Bool
  refine ⟨N, M, ?_⟩
  intro I instOrder X instFinite μ hμ A K L Q hK hL hKL hdense hfree
  let C : Face 3 I → Face 1 I → Bool := fun e s =>
    decide (error < A.facePairSetMass μ (A.link Q (s.val.orderEmbOfFin s.property 0)) e)
  obtain ⟨K₁, L₁, hK₁, hL₁, hKcard, hLcard, c, hc⟩ :=
    hRamsey I I K L hK hL C
  have hcolour (l : I) (hl : l ∈ L₁) (i j k : I)
      (hi : i ∈ K₁) (hj : j ∈ K₁) (hk : k ∈ K₁)
      (hij : i < j) (hjk : j < k) :
      decide (error < A.pairSetMass μ (A.link Q l) i j k) = c := by
    let e := indexTriple i j k hij.ne (hij.trans hjk).ne hjk.ne
    let s : Face 1 I := ⟨{l}, by simp⟩
    have he : e.val ⊆ K₁ := by
      simp only [e, indexTriple, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hi, hj, hk⟩
    have hs : s.val ⊆ L₁ := Finset.singleton_subset_iff.mpr hl
    have hfirst : s.val.orderEmbOfFin s.property 0 = l := by
      have hh := s.val.orderEmbOfFin_mem s.property 0
      simpa only [s, Finset.mem_singleton] using hh
    have hh := hc e s he hs
    change decide (error < A.facePairSetMass μ
      (A.link Q (s.val.orderEmbOfFin s.property 0)) e) = c at hh
    rw [hfirst] at hh
    dsimp only [e] at hh
    rw [A.facePairSetMass_indexTriple μ (A.link Q l) i j k hij hjk] at hh
    exact hh
  have hKL₁ : Disjoint K₁ L₁ := hKL.mono hK₁ hL₁
  cases c with
  | false =>
    have hholes (l : I) (hl : l ∈ L₁) :
        A.Hole μ K₁ (A.link Q l) error d := by
      refine ⟨hdense.link_width Q K₁ l ?_, ?_⟩
      · intro hlK
        exact Finset.disjoint_left.mp hKL₁ hlK hl
      · intro i hi j hj k hk hij hik hjk
        change A.pairSetMass μ (A.link Q l) i j k ≤ error
        apply A.pairSetMass_prop_of_ordered μ (A.link Q l) K₁ (fun z => z ≤ error)
          (fun i hi j hj k hk hij hjk => ?_) i j k hi hj hk hij hik hjk
        exact le_of_not_gt (of_decide_eq_false (hcolour l hl i j k hi hj hk hij hjk))
    obtain ⟨K', hK', hK'card⟩ := Finset.exists_subset_card_eq
      (show t ≤ K₁.card by rw [hKcard]; exact Nat.le_max_left _ _)
    obtain ⟨L', hL', hL'card⟩ := Finset.exists_subset_card_eq
      (show t ≤ L₁.card by rw [hLcard]; exact Nat.le_max_left _ _)
    exact ⟨K', L', hK'.trans hK₁, hL'.trans hL₁, hK'card, hL'card,
      fun l hl => (hholes l (hL' hl)).restrict hK'⟩
  | true =>
    have hlink : ∀ l ∈ L₁, ∀ i ∈ K₁, ∀ j ∈ K₁, ∀ k ∈ K₁,
        i ≠ j → i ≠ k → j ≠ k → error <
          A.tripleMass μ i j k (A.link Q l i j) (A.link Q l i k) (A.link Q l j k) := by
      intro l hl i hi j hj k hk hij hik hjk
      change error < A.pairSetMass μ (A.link Q l) i j k
      apply A.pairSetMass_prop_of_ordered μ (A.link Q l) K₁ (fun z => error < z)
        (fun i hi j hj k hk hij hjk => ?_) i j k hi hj hk hij hik hjk
      exact of_decide_eq_true (hcolour l hl i j k hi hj hk hij hjk)
    have hlbudget' : 1 ≤ error * (L₁.card : ℝ) := by
      rw [hLcard]
      exact hlbudget
    have hkbudget' : 3 ≤ d ^ (L₁.card ^ 2) * (K₁.card : ℝ) := by
      rw [hLcard, hKcard]
      exact hkbudget
    exact (hfree (A.exists_five_of_dense_links μ hμ K₁ L₁ Q hd.le hdone
      hKL₁ hlbudget' hkbudget' hdense hlink)).elim

end SingletonTransfer.Cherry.PairSystem
