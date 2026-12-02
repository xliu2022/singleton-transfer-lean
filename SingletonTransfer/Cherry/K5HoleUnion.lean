module

public import SingletonTransfer.Cherry.K5HoleClasses
public import SingletonTransfer.Cherry.K5LinkPreprocessing

/-!
# Unions of equivalent wide holes

The weighted finite form of Lemma 4.13 of
Berger--Piga--Reiher--Rödl--Schacht, arXiv:2206.07354.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset K5Averaging Palette WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {X : Type v} [Fintype X]

theorem tripleMass_pairSet_swap (A : PairSystem I X) (μ : X → ℝ)
    (Φ : PairSet I X) (i j k : I) :
    A.tripleMass μ i j k (Φ i j) (Φ i k) (Φ j k) =
      A.tripleMass μ j i k (Φ j i) (Φ j k) (Φ i k) := by
  simpa only [Φ.symmetric j i] using A.tripleMass_swap μ i j k (Φ i j) (Φ i k) (Φ j k)

theorem tripleMass_pairSet_cycle (A : PairSystem I X) (μ : X → ℝ)
    (Φ : PairSet I X) (i j k : I) :
    A.tripleMass μ i j k (Φ i j) (Φ i k) (Φ j k) =
      A.tripleMass μ j k i (Φ j k) (Φ j i) (Φ k i) := by
  simpa only [Φ.symmetric j i, Φ.symmetric k i] using
    A.tripleMass_cycle μ i j k (Φ i j) (Φ i k) (Φ j k)

theorem tripleMass_pairSet_swap_last (A : PairSystem I X) (μ : X → ℝ)
    (Φ : PairSet I X) (i j k : I) :
    A.tripleMass μ i j k (Φ i j) (Φ i k) (Φ j k) =
      A.tripleMass μ i k j (Φ i k) (Φ i j) (Φ k j) :=
  (A.tripleMass_pairSet_swap μ Φ i j k).trans (A.tripleMass_pairSet_cycle μ Φ j i k)

theorem Hole.of_ordered [LinearOrder I] {A : PairSystem I X} {μ : X → ℝ}
    {J : Finset I} {Φ : PairSet I X} {error width : ℝ}
    (hwidth : HasWidth μ J Φ width)
    (h : ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i < j → j < k →
      A.tripleMass μ i j k (Φ i j) (Φ i k) (Φ j k) ≤ error) :
    A.Hole μ J Φ error width := by
  refine ⟨hwidth, ?_⟩
  intro i hi j hj k hk hij hik hjk
  rcases lt_or_gt_of_ne hij with hij | hji
  · rcases lt_or_gt_of_ne hjk with hjk | hkj
    · exact h i hi j hj k hk hij hjk
    · rcases lt_or_gt_of_ne hik with hik | hki
      · rw [A.tripleMass_pairSet_swap_last]
        exact h i hi k hk j hj hik hkj
      · rw [A.tripleMass_pairSet_cycle μ Φ i j k, A.tripleMass_pairSet_cycle μ Φ j k i]
        exact h k hk i hi j hj hki hij
  · rcases lt_or_gt_of_ne hik with hik | hki
    · rw [A.tripleMass_pairSet_swap]
      exact h j hj i hi k hk hji hik
    · rcases lt_or_gt_of_ne hjk with hjk | hkj
      · rw [A.tripleMass_pairSet_cycle]
        exact h j hj k hk i hi hjk hki
      · rw [A.tripleMass_pairSet_swap_last μ Φ i j k,
          A.tripleMass_pairSet_cycle μ Φ i k j]
        exact h k hk j hj i hi hkj hji

theorem tripleMass_left_union_le (A : PairSystem I X) {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (i j k : I) (U U' V W : Finset X) :
    A.tripleMass μ i j k (U ∪ U') V W ≤
      A.tripleMass μ i j k U V W + A.tripleMass μ i j k U' V W := by
  calc
    _ = A.tripleMass μ j k i W (U ∪ U') V := A.tripleMass_cycle μ i j k _ _ _
    _ ≤ A.tripleMass μ j k i W U V + A.tripleMass μ j k i W U' V :=
      A.tripleMass_middle_union_le hμ j k i W U U' V
    _ = _ := by rw [← A.tripleMass_cycle μ i j k U V W,
        ← A.tripleMass_cycle μ i j k U' V W]

theorem tripleMass_right_union_le (A : PairSystem I X) {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (i j k : I) (U V W W' : Finset X) :
    A.tripleMass μ i j k U V (W ∪ W') ≤
      A.tripleMass μ i j k U V W + A.tripleMass μ i j k U V W' := by
  calc
    _ = A.tripleMass μ j i k U (W ∪ W') V := A.tripleMass_swap μ i j k _ _ _
    _ ≤ A.tripleMass μ j i k U W V + A.tripleMass μ j i k U W' V :=
      A.tripleMass_middle_union_le hμ j i k U W W' V
    _ = _ := by rw [← A.tripleMass_swap μ i j k U V W,
        ← A.tripleMass_swap μ i j k U V W']

def chooseHole (Φ Ψ : PairSet I X) (b : Bool) : PairSet I X := if b then Φ else Ψ

omit [Fintype X] in
@[simp] theorem chooseHole_true (Φ Ψ : PairSet I X) : chooseHole Φ Ψ true = Φ := by
  simp [chooseHole]

omit [Fintype X] in
@[simp] theorem chooseHole_false (Φ Ψ : PairSet I X) : chooseHole Φ Ψ false = Ψ := by
  simp [chooseHole]

theorem tripleMass_union_choice (A : PairSystem I X) {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (Φ Ψ : PairSet I X) (i j k : I) {d : ℝ}
    (h : d ≤ A.tripleMass μ i j k ((Φ ∪ Ψ) i j) ((Φ ∪ Ψ) i k) ((Φ ∪ Ψ) j k)) :
    ∃ χ : Fin 3 → Bool, d / 8 ≤ A.tripleMass μ i j k
      (chooseHole Φ Ψ (χ 2) i j) (chooseHole Φ Ψ (χ 1) i k) (chooseHole Φ Ψ (χ 0) j k) := by
  have hleft := A.tripleMass_left_union_le hμ i j k
    (Φ i j) (Ψ i j) (Φ i k ∪ Ψ i k) (Φ j k ∪ Ψ j k)
  have h₁ : ∃ a : Bool, d / 2 ≤ A.tripleMass μ i j k
      (chooseHole Φ Ψ a i j) (Φ i k ∪ Ψ i k) (Φ j k ∪ Ψ j k) := by
    by_cases hp : d / 2 ≤ A.tripleMass μ i j k
        (Φ i j) (Φ i k ∪ Ψ i k) (Φ j k ∪ Ψ j k)
    · exact ⟨true, hp⟩
    · refine ⟨false, ?_⟩
      rw [chooseHole_false]
      change d ≤ A.tripleMass μ i j k (Φ i j ∪ Ψ i j) (Φ i k ∪ Ψ i k)
        (Φ j k ∪ Ψ j k) at h
      linarith
  obtain ⟨a, ha⟩ := h₁
  have hmiddle := A.tripleMass_middle_union_le hμ i j k
    (chooseHole Φ Ψ a i j) (Φ i k) (Ψ i k) (Φ j k ∪ Ψ j k)
  have h₂ : ∃ b : Bool, d / 4 ≤ A.tripleMass μ i j k
      (chooseHole Φ Ψ a i j) (chooseHole Φ Ψ b i k) (Φ j k ∪ Ψ j k) := by
    by_cases hp : d / 4 ≤ A.tripleMass μ i j k
        (chooseHole Φ Ψ a i j) (Φ i k) (Φ j k ∪ Ψ j k)
    · exact ⟨true, hp⟩
    · refine ⟨false, ?_⟩
      rw [chooseHole_false]
      linarith
  obtain ⟨b, hb⟩ := h₂
  have hright := A.tripleMass_right_union_le hμ i j k
    (chooseHole Φ Ψ a i j) (chooseHole Φ Ψ b i k) (Φ j k) (Ψ j k)
  have h₃ : ∃ c : Bool, d / 8 ≤ A.tripleMass μ i j k
      (chooseHole Φ Ψ a i j) (chooseHole Φ Ψ b i k) (chooseHole Φ Ψ c j k) := by
    by_cases hp : d / 8 ≤ A.tripleMass μ i j k
        (chooseHole Φ Ψ a i j) (chooseHole Φ Ψ b i k) (Φ j k)
    · exact ⟨true, hp⟩
    · refine ⟨false, ?_⟩
      rw [chooseHole_false]
      linarith
  obtain ⟨c, hc⟩ := h₃
  exact ⟨![c, b, a], hc⟩

/-- With at most two hole classes, the two holes opposite an equivalent
pair cannot be disjoint from each other. -/
theorem exists_opposite_holes_not_disjoint {ε : ℝ} (hε : 0 < ε) :
    ∃ error : ℝ, 0 < error ∧ ∃ N : ℕ,
      ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
        (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
        ∀ (J : Finset I) (Φ Ψ Λ Ρ : PairSet I X), N ≤ J.card → A.Wicked μ ε →
        A.Hole μ J Φ error (1 / 3 + ε) → A.Hole μ J Ψ error (1 / 3 + ε) →
        A.Hole μ J Λ error (1 / 3 + ε) → A.Hole μ J Ρ error (1 / 3 + ε) →
        Intersects μ J Φ Ψ ε → DisjointAt μ J Φ Λ ε → DisjointAt μ J Ψ Ρ ε →
        ¬ DisjointAt μ J Λ Ρ ε := by
  obtain ⟨error, he, hclasses⟩ := exists_two_hole_classes.{u,v} hε
  obtain ⟨N, hN⟩ := hclasses 4 2
  refine ⟨error, he, N, ?_⟩
  intro I instI X instX A μ hμ J Φ Ψ Λ Ρ hJ hwicked hΦ hΨ hΛ hΡ hΦΨ hΦΛ hΨΡ hΛΡ
  let holes : Fin 4 → PairSet I X := ![Φ, Ψ, Λ, Ρ]
  have hholes (a : Fin 4) : A.Hole μ J (holes a) error (1 / 3 + ε) := by
    fin_cases a <;> assumption
  obtain ⟨K, hKJ, hK, colour, hc⟩ := hN I X A μ hμ J holes hJ hwicked hholes
  have h01 : colour 0 = colour 1 := (hc 0 1).1.mpr (hΦΨ.restrict hKJ)
  have h02 : colour 0 ≠ colour 2 := (hc 0 2).2.mpr (hΦΛ.restrict hKJ)
  have h13 : colour 1 ≠ colour 3 := (hc 1 3).2.mpr (hΨΡ.restrict hKJ)
  have h23 : colour 2 = colour 3 := by omega
  exact intersects_or_disjoint_exclusive hK ((hc 2 3).1.mp h23) (hΛΡ.restrict hKJ)

theorem exists_equivalent_hole_links_not_disjoint {ε : ℝ} (hε : 0 < ε) :
    ∃ error : ℝ, 0 < error ∧ ∃ N : ℕ,
      ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
        (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
        ∀ (K L M : Finset I) (Q R : I → I → X) (Φ Ψ : PairSet I X),
        N ≤ K.card → L.Nonempty → M.Nonempty → A.Wicked μ ε →
        A.Hole μ K Φ error (1 / 3 + ε) → A.Hole μ K Ψ error (1 / 3 + ε) →
        Intersects μ K Φ Ψ ε →
        (∀ l ∈ L, A.Hole μ K (A.link Q l) error (1 / 3 + ε)) →
        (∀ m ∈ M, A.Hole μ K (A.link R m) error (1 / 3 + ε)) →
        (∀ i ∈ K, ∀ l ∈ L, Q i l ∈ Φ i l) →
        (∀ i ∈ K, ∀ m ∈ M, R i m ∈ Ψ i m) →
        (∀ l ∈ L, ∀ i ∈ K, ∀ j ∈ K, i ≠ j →
          ¬ A.Exceptional μ Φ ε l i j (Q i l) (Q j l)) →
        (∀ m ∈ M, ∀ i ∈ K, ∀ j ∈ K, i ≠ j →
          ¬ A.Exceptional μ Ψ ε m i j (R i m) (R j m)) →
        ¬ A.DisjointLinks μ K L M Q R ε := by
  obtain ⟨error, he, N, hN⟩ := exists_opposite_holes_not_disjoint.{u,v} hε
  refine ⟨error, he, N, ?_⟩
  intro I instI X instX A μ hμ K L M Q R Φ Ψ hK hL hM hwicked hΦ hΨ hΦΨ
    hQhole hRhole hQ hR hQavoid hRavoid hdisjoint
  obtain ⟨l, hl⟩ := hL
  obtain ⟨m, hm⟩ := hM
  apply hN I X A μ hμ K Φ Ψ (A.link Q l) (A.link R m) hK hwicked
    hΦ hΨ (hQhole l hl) (hRhole m hm) hΦΨ ?_ ?_ (hdisjoint l hl m hm)
  · apply DisjointAt.symm
    intro i hi j hj hij
    exact A.link_hole_mass_lt_of_nonexceptional μ Q Φ l i j
      (hQ i hi l hl) (hQ j hj l hl) (hQavoid l hl i hi j hj hij)
  · apply DisjointAt.symm
    intro i hi j hj hij
    exact A.link_hole_mass_lt_of_nonexceptional μ R Ψ m i j
      (hR i hi m hm) (hR j hj m hm) (hRavoid m hm i hi j hj hij)

private theorem exists_three_ordered_blocks (N : ℕ) :
    ∃ K L M : Finset (Fin (3 * N)),
      K.card = N ∧ L.card = N ∧ M.card = N ∧
      (∀ i ∈ K, ∀ j ∈ L, i < j) ∧ (∀ j ∈ L, ∀ k ∈ M, j < k) := by
  let b0 : Fin N ↪ Fin (3 * N) :=
    ⟨fun i => ⟨i.val, by omega⟩, by
      intro i j h
      exact Fin.ext (congrArg (fun z : Fin (3 * N) => z.val) h)⟩
  let b1 : Fin N ↪ Fin (3 * N) :=
    ⟨fun i => ⟨N + i.val, by omega⟩, by
      intro i j h
      apply Fin.ext
      have he := congrArg Fin.val h
      dsimp at he
      omega⟩
  let b2 : Fin N ↪ Fin (3 * N) :=
    ⟨fun i => ⟨2 * N + i.val, by omega⟩, by
      intro i j h
      apply Fin.ext
      have he := congrArg Fin.val h
      dsimp at he
      omega⟩
  refine ⟨univ.map b0, univ.map b1, univ.map b2, by simp, by simp, by simp, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨a, _, rfl⟩ := mem_map.mp hi
    obtain ⟨b, _, rfl⟩ := mem_map.mp hj
    change a.val < N + b.val
    omega
  · intro j hj k hk
    obtain ⟨a, _, rfl⟩ := mem_map.mp hj
    obtain ⟨b, _, rfl⟩ := mem_map.mp hk
    change N + a.val < 2 * N + b.val
    omega

private theorem strengthen_link_width {A : PairSystem I X} {μ : X → ℝ}
    {K : Finset I} {Q : I → I → X} {l : I} {error width d : ℝ}
    (h : A.Hole μ K (A.link Q l) error width) (hdense : A.CompletionDense μ d)
    (hl : l ∉ K) : A.Hole μ K (A.link Q l) error d :=
  ⟨hdense.link_width Q K l hl, h.2⟩

/-- Equivalent accurate holes cannot contain a large inhabited triple of
transversals which avoids all their exceptional cherries. -/
theorem exists_no_equivalent_hole_transversals {ε : ℝ} (hε : 0 < ε) :
    ∃ error : ℝ, 0 < error ∧ ∃ N : ℕ, 0 < N ∧
      ∀ (X : Type v) [Fintype X] (A : PairSystem (Fin (3 * N)) X) (μ : X → ℝ),
        IsProbabilityWeight μ → ∀ (Φ Ψ : PairSet (Fin (3 * N)) X),
        A.Wicked μ ε → A.Hole μ univ Φ error (1 / 3 + ε) →
        A.Hole μ univ Ψ error (1 / 3 + ε) → Intersects μ univ Φ Ψ ε →
        ∀ (χ : Fin 3 → Bool) (T : Fin 3 → Fin (3 * N) → Fin (3 * N) → X),
        (∀ s i j, T s i j = T s j i) →
        (∀ i j k, i < j → j < k →
          T 2 i j ∈ chooseHole Φ Ψ (χ 2) i j ∧ T 1 i k ∈ chooseHole Φ Ψ (χ 1) i k ∧
          T 0 j k ∈ chooseHole Φ Ψ (χ 0) j k ∧ A.Edge i j k (T 2 i j) (T 1 i k) (T 0 j k)) →
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ s s',
          ¬ (A.Exceptional μ Φ ε i j k (T s i j) (T s' i k) ∨
            A.Exceptional μ Ψ ε i j k (T s i j) (T s' i k))) → False := by
  obtain ⟨error, he, n, hlinks⟩ := exists_equivalent_hole_links_not_disjoint.{0,v} hε
  obtain ⟨p, hprep⟩ := exists_preprocessed_links.{0,v} (max 2 n) hε
    (by norm_num : 0 < (1 : ℝ) / 3) (by norm_num) he
  let N := max p 1
  refine ⟨error, he, N, by omega, ?_⟩
  intro X inst A μ hμ Φ Ψ hwicked hΦ hΨ hΦΨ χ T hsym htrip havoid
  obtain ⟨K, L, M, hK, hL, hM, hKLord, hLMord⟩ := exists_three_ordered_blocks N
  obtain ⟨k₀, hk₀⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨l₀, hl₀⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨m₀, hm₀⟩ := card_pos.mp (show 0 < M.card by omega)
  have hKMord : ∀ k ∈ K, ∀ m ∈ M, k < m :=
    fun k hk m hm => (hKLord k hk l₀ hl₀).trans (hLMord l₀ hl₀ m hm)
  have hKL : Disjoint K L := disjoint_left.mpr
    (fun i hi hj => (lt_irrefl i) (hKLord i hi i hj))
  have hKM : Disjoint K M := disjoint_left.mpr
    (fun i hi hj => (lt_irrefl i) (hKMord i hi i hj))
  have hLM : Disjoint L M := disjoint_left.mpr
    (fun i hi hj => (lt_irrefl i) (hLMord i hi i hj))
  have hinh : A.Inhabited K L M (T 2) (T 1) (T 0) := by
    intro k hk l hl m hm
    exact (htrip k l m (hKLord k hk l hl) (hLMord l hl m hm)).2.2.2
  have hQ : ∀ k ∈ K, ∀ l ∈ L, T 2 k l ∈ chooseHole Φ Ψ (χ 2) k l := by
    intro k hk l hl
    exact (htrip k l m₀ (hKLord k hk l hl) (hLMord l hl m₀ hm₀)).1
  have hR : ∀ k ∈ K, ∀ m ∈ M, T 1 k m ∈ chooseHole Φ Ψ (χ 1) k m := by
    intro k hk m hm
    exact (htrip k l₀ m (hKLord k hk l₀ hl₀) (hLMord l₀ hl₀ m hm)).2.1
  have hS : ∀ l ∈ L, ∀ m ∈ M, T 0 l m ∈ chooseHole Φ Ψ (χ 0) l m := by
    intro l hl m hm
    exact (htrip k₀ l m (hKLord k₀ hk₀ l hl) (hLMord l hl m hm)).2.2.1
  have hh (b : Bool) : A.Hole μ univ (chooseHole Φ Ψ b) error (1 / 3 + ε) := by
    cases b <;> simp only [chooseHole_false, chooseHole_true] <;> assumption
  have hi (a b : Bool) : Intersects μ univ (chooseHole Φ Ψ a) (chooseHole Φ Ψ b) ε := by
    cases a <;> cases b <;> simp only [chooseHole_false, chooseHole_true]
    · exact hΨ.1.intersects_self
    · exact hΦΨ.symm
    · exact hΦΨ
    · exact hΦ.1.intersects_self
  have ha (b : Bool) (s : Fin 3) (i j k : Fin (3 * N))
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ¬ A.Exceptional μ (chooseHole Φ Ψ b) ε i j k (T s i j) (T s i k) := by
    cases b
    · exact fun h => havoid i j k hij hik hjk s s (Or.inr h)
    · exact fun h => havoid i j k hij hik hjk s s (Or.inl h)
  have har (b : Bool) (s : Fin 3) (i j k : Fin (3 * N))
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ¬ A.Exceptional μ (chooseHole Φ Ψ b) ε i j k (T s j i) (T s k i) := by
    rw [hsym s j i, hsym s k i]
    exact ha b s i j k hij hik hjk
  have hdense : A.CompletionDense μ (1 / 3) := by
    intro i j k hij hik hjk a b
    exact (show (1 : ℝ) / 3 ≤ 1 / 3 + ε by linarith).trans
      (hwicked.1 i j k hij hik hjk a b)
  obtain ⟨K', L', M', hK', hL', hM', hcK, hcL, hcM, hholes, hclass⟩ :=
    hprep (Fin (3 * N)) X A μ hμ K L M (T 2) (T 1) (T 0)
      (by omega) (by omega) (by omega) hKL hKM hLM hinh hdense hwicked.2
  have hKpos : K'.Nonempty := card_pos.mp (by omega)
  have hLpos : L'.Nonempty := card_pos.mp (by omega)
  have hMpos : M'.Nonempty := card_pos.mp (by omega)
  have hnQR : ¬ A.DisjointLinks μ K' L' M' (T 2) (T 1) ε := by
    apply hlinks (Fin (3 * N)) X A μ hμ K' L' M' (T 2) (T 1)
      (chooseHole Φ Ψ (χ 2)) (chooseHole Φ Ψ (χ 1))
      (by omega) hLpos hMpos hwicked ((hh _).restrict (subset_univ _))
      ((hh _).restrict (subset_univ _)) ((hi _ _).restrict (subset_univ _))
    · intro l hl
      exact strengthen_link_width (hholes.1 l hl) hwicked.1
        (fun hk => (hKLord l (hK' hk) l (hL' hl)).false)
    · intro m hm
      exact strengthen_link_width (hholes.2.2.1 m hm) hwicked.1
        (fun hk => (hKMord m (hK' hk) m (hM' hm)).false)
    · exact fun k hk l hl => hQ k (hK' hk) l (hL' hl)
    · exact fun k hk m hm => hR k (hK' hk) m (hM' hm)
    · intro l hl i hii j hjj hij
      exact har (χ 2) 2 l i j (hKLord i (hK' hii) l (hL' hl)).ne'
        (hKLord j (hK' hjj) l (hL' hl)).ne' hij
    · intro m hm i hii j hjj hij
      exact har (χ 1) 1 m i j (hKMord i (hK' hii) m (hM' hm)).ne'
        (hKMord j (hK' hjj) m (hM' hm)).ne' hij
  have hnQS : ¬ A.DisjointLinks μ L' K' M' (fun i j => T 2 j i) (T 0) ε := by
    apply hlinks (Fin (3 * N)) X A μ hμ L' K' M' (fun i j => T 2 j i) (T 0)
      (chooseHole Φ Ψ (χ 2)) (chooseHole Φ Ψ (χ 0))
      (by omega) hKpos hMpos hwicked ((hh _).restrict (subset_univ _))
      ((hh _).restrict (subset_univ _)) ((hi _ _).restrict (subset_univ _))
    · intro k hk
      exact strengthen_link_width (hholes.2.1 k hk) hwicked.1
        (fun hl => (hKLord k (hK' hk) k (hL' hl)).false)
    · intro m hm
      exact strengthen_link_width (hholes.2.2.2.2.1 m hm) hwicked.1
        (fun hl => (hLMord m (hL' hl) m (hM' hm)).false)
    · intro l hl k hk
      simpa only [(chooseHole Φ Ψ (χ 2)).symmetric l k] using hQ k (hK' hk) l (hL' hl)
    · exact fun l hl m hm => hS l (hL' hl) m (hM' hm)
    · intro k hk i hii j hjj hij
      exact ha (χ 2) 2 k i j (hKLord k (hK' hk) i (hL' hii)).ne
        (hKLord k (hK' hk) j (hL' hjj)).ne hij
    · intro m hm i hii j hjj hij
      exact har (χ 0) 0 m i j (hLMord i (hL' hii) m (hM' hm)).ne'
        (hLMord j (hL' hjj) m (hM' hm)).ne' hij
  rcases hclass.2.2.2 with h | h | h
  · exact hnQR h.1
  · exact hnQR h.1
  · exact hnQS h.1

theorem exists_uniform_union_restriction (m : ℕ) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ (J : Finset I) (Φ Ψ : PairSet I X) (d : ℝ), N ≤ J.card →
      (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i < j → j < k →
        d ≤ A.tripleMass μ i j k ((Φ ∪ Ψ) i j) ((Φ ∪ Ψ) i k) ((Φ ∪ Ψ) j k)) →
      ∃ K : Finset I, K ⊆ J ∧ K.card = m ∧ ∃ χ : Fin 3 → Bool,
        ∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, i < j → j < k →
          d / 8 ≤ A.tripleMass μ i j k (chooseHole Φ Ψ (χ 2) i j)
            (chooseHole Φ Ψ (χ 1) i k) (chooseHole Φ Ψ (χ 0) j k) := by
  classical
  obtain ⟨N, hN⟩ := Ramsey.exists_mono_subset 3 m (Fin 3 → Bool)
  refine ⟨N, ?_⟩
  intro I instI X instX A μ hμ J Φ Ψ d hJ hdense
  let P : Face 3 I → (Fin 3 → Bool) → Prop := fun e χ =>
    let f := e.val.orderEmbOfFin e.property
    d / 8 ≤ A.tripleMass μ (f 0) (f 1) (f 2)
      (chooseHole Φ Ψ (χ 2) (f 0) (f 1)) (chooseHole Φ Ψ (χ 1) (f 0) (f 2))
      (chooseHole Φ Ψ (χ 0) (f 1) (f 2))
  let C : Face 3 I → (Fin 3 → Bool) := fun e =>
    if h : ∃ χ, P e χ then Classical.choose h else fun _ => false
  have hvalid (e : Face 3 I) (he : e.val ⊆ J) : P e (C e) := by
    let f := e.val.orderEmbOfFin e.property
    have hex : ∃ χ, P e χ := A.tripleMass_union_choice hμ.1 Φ Ψ (f 0) (f 1) (f 2)
      (hdense (f 0) (he (e.val.orderEmbOfFin_mem e.property 0))
        (f 1) (he (e.val.orderEmbOfFin_mem e.property 1))
        (f 2) (he (e.val.orderEmbOfFin_mem e.property 2))
        (f.strictMono (by decide : (0 : Fin 3) < 1))
        (f.strictMono (by decide : (1 : Fin 3) < 2)))
    dsimp only [C]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  obtain ⟨K, hKJ, hK, χ, hc⟩ := hN I J hJ C
  refine ⟨K, hKJ, hK, χ, ?_⟩
  intro i hi j hj k hk hij hjk
  let e := indexTriple i j k hij.ne (hij.trans hjk).ne hjk.ne
  have heK : e.val ⊆ K := by
    intro x hx
    simp only [e, indexTriple, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h := hvalid e (heK.trans hKJ)
  rw [hc e heK] at h
  dsimp only [P] at h
  have he : e.val.orderEmbOfFin e.property = K5Sampling.tripleEmbedding i j k hij hjk := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro a
    change ![i, j, k] a ∈ ({i, j, k} : Finset I)
    fin_cases a <;> simp
  have h0 : K5Sampling.tripleEmbedding i j k hij hjk (0 : Fin 3) = i := rfl
  have h1 : K5Sampling.tripleEmbedding i j k hij hjk (1 : Fin 3) = j := rfl
  have h2 : K5Sampling.tripleEmbedding i j k hij hjk (2 : Fin 3) = k := rfl
  simpa only [he, h0, h1, h2] using h

theorem exists_homogeneous_hole_density (t : ℕ) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ) (J : Finset I) (Φ : PairSet I X) (d : ℝ),
      N ≤ J.card → ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧
        ((∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, i < j → j < k →
          A.tripleMass μ i j k (Φ i j) (Φ i k) (Φ j k) ≤ d) ∨
         (∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, i < j → j < k →
          d < A.tripleMass μ i j k (Φ i j) (Φ i k) (Φ j k))) := by
  classical
  obtain ⟨N, hN⟩ := Ramsey.exists_mono_subset 3 t Bool
  refine ⟨N, ?_⟩
  intro I instI X instX A μ J Φ d hJ
  let C : Face 3 I → Bool := fun e =>
    let f := e.val.orderEmbOfFin e.property
    decide (d < A.tripleMass μ (f 0) (f 1) (f 2) (Φ (f 0) (f 1))
      (Φ (f 0) (f 2)) (Φ (f 1) (f 2)))
  obtain ⟨K, hKJ, hK, c, hc⟩ := hN I J hJ C
  have hcolour {i j k : I} (hi : i ∈ K) (hj : j ∈ K) (hk : k ∈ K)
      (hij : i < j) (hjk : j < k) :
      decide (d < A.tripleMass μ i j k (Φ i j) (Φ i k) (Φ j k)) = c := by
    have h := hc (indexTriple i j k hij.ne (hij.trans hjk).ne hjk.ne) (by
      intro x hx
      simp only [indexTriple, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
    dsimp only [C] at h
    have he : (indexTriple i j k hij.ne (hij.trans hjk).ne hjk.ne).val.orderEmbOfFin
        (indexTriple i j k hij.ne (hij.trans hjk).ne hjk.ne).property =
        K5Sampling.tripleEmbedding i j k hij hjk := by
      symm
      apply Finset.orderEmbOfFin_unique'
      intro a
      change ![i, j, k] a ∈ ({i, j, k} : Finset I)
      fin_cases a <;> simp
    simp only [he] at h
    exact h
  refine ⟨K, hKJ, hK, ?_⟩
  cases c with
  | false =>
      left
      intro i hi j hj k hk hij hjk
      exact le_of_not_gt (by simpa only [decide_eq_false_iff_not] using hcolour hi hj hk hij hjk)
  | true =>
      right
      intro i hi j hj k hk hij hjk
      simpa only [decide_eq_true_eq] using hcolour hi hj hk hij hjk

private def pullbackPairSet {J : Type*} (Φ : PairSet I X) (f : J → I) : PairSet J X where
  sets i j := Φ (f i) (f j)
  symmetric i j := Φ.symmetric (f i) (f j)

theorem exists_hole_union_obstruction {error ε : ℝ}
    (herror : 0 < error) (hε : 0 < ε) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ n : ℕ,
      ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
        (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
        ∀ (J : Finset I) (Φ Ψ : PairSet I X), n ≤ J.card → A.Wicked μ ε →
        A.Hole μ J Φ ν (1 / 3 + ε) → A.Hole μ J Ψ ν (1 / 3 + ε) →
        Intersects μ J Φ Ψ ε →
        (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i < j → j < k →
          error ≤ A.tripleMass μ i j k ((Φ ∪ Ψ) i j) ((Φ ∪ Ψ) i k) ((Φ ∪ Ψ) j k)) →
        False := by
  obtain ⟨small, hsmall, N, hN, hforce⟩ := exists_no_equivalent_hole_transversals.{v} hε
  obtain ⟨m, τ, hτ, hsample⟩ := exists_avoiding_ordered_transversals.{v}
    (3 * N) (by omega) (by positivity : 0 < error / 8)
  obtain ⟨n, hramsey⟩ := exists_uniform_union_restriction.{u,v} m
  let ν := min small (τ * ε / 3)
  have hνsmall : ν ≤ small := min_le_left _ _
  have hνsample : ν ≤ τ * ε / 3 := min_le_right _ _
  refine ⟨ν, lt_min hsmall (by positivity), n, ?_⟩
  intro I instI X instX A μ hμ J Φ Ψ hJ hwicked hΦ hΨ hΦΨ hdense
  obtain ⟨K, hKJ, hK, χ, hrestricted⟩ := hramsey I X A μ hμ J Φ Ψ error hJ hdense
  let g : Fin m ↪o I := K.orderEmbOfFin hK
  have hg (i : Fin m) : g i ∈ J := hKJ (K.orderEmbOfFin_mem hK i)
  let B : Fin m → Fin m → Fin m → X → X → X → Prop := fun i j k a b c =>
    a ∈ chooseHole Φ Ψ (χ 2) (g i) (g j) ∧ b ∈ chooseHole Φ Ψ (χ 1) (g i) (g k) ∧
    c ∈ chooseHole Φ Ψ (χ 0) (g j) (g k) ∧ A.Edge (g i) (g j) (g k) a b c
  let bad : Fin m → Fin m → Fin m → X → X → Prop := fun i j k a b =>
    A.Exceptional μ Φ ε (g i) (g j) (g k) a b ∨
    A.Exceptional μ Ψ ε (g i) (g j) (g k) a b
  have hden : ∀ i j k, i < j → j < k →
      error / 8 ≤ mean μ (fun a => mean μ (fun b => event μ (B i j k a b))) := by
    intro i j k hij hjk
    have h := hrestricted (g i) (K.orderEmbOfFin_mem hK i)
      (g j) (K.orderEmbOfFin_mem hK j) (g k) (K.orderEmbOfFin_mem hK k)
      (g.strictMono hij) (g.strictMono hjk)
    apply h.trans_eq
    rw [tripleMass_expansion]
    apply congrArg (mean μ)
    funext a
    apply congrArg (mean μ)
    funext b
    unfold event
    apply congrArg (mean μ)
    funext c
    dsimp only [B]
    split_ifs <;> rfl
  have hbad : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      mean μ (fun a => event μ (bad i j k a)) ≤ τ := by
    intro i j k hij hik hjk
    have h := A.three_holes_exceptional_union_le hμ hε hΦ hΨ hΨ
      (hg i) (hg j) (hg k) (g.injective.ne hij) (g.injective.ne hik) (g.injective.ne hjk)
    have hsum : mean μ (fun a => event μ (bad i j k a)) ≤ 3 * ν / ε := by
      simpa only [bad, or_self] using h
    apply hsum.trans
    apply (div_le_iff₀ hε).mpr
    linarith
  obtain ⟨f, T, hsym, hinh, havoid⟩ := hsample X μ hμ B bad hden hbad
  let e : Fin (3 * N) ↪ I := f.toEmbedding.trans g.toEmbedding
  have he (i : Fin (3 * N)) : e i ∈ J := hg (f i)
  have hh (H : PairSet I X) (hH : A.Hole μ J H ν (1 / 3 + ε)) :
      (A.reindex e).Hole μ univ (pullbackPairSet H e) small (1 / 3 + ε) := by
    refine ⟨?_, ?_⟩
    · intro i _ j _ hij
      exact hH.1 (e i) (he i) (e j) (he j) (e.injective.ne hij)
    · intro i _ j _ k _ hij hik hjk
      exact (hH.2 (e i) (he i) (e j) (he j) (e k) (he k)
        (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)).trans hνsmall
  have hc (b : Bool) (i j : Fin (3 * N)) :
      chooseHole (pullbackPairSet Φ e) (pullbackPairSet Ψ e) b i j =
        chooseHole Φ Ψ b (e i) (e j) := by
    cases b <;> simp only [chooseHole_false, chooseHole_true] <;> rfl
  apply hforce X (A.reindex e) μ hμ (pullbackPairSet Φ e) (pullbackPairSet Ψ e)
    ⟨hwicked.1.reindex e, hwicked.2.reindex e⟩ (hh Φ hΦ) (hh Ψ hΨ) ?_
    χ (fun s i j => T s (f i) (f j)) (fun s i j => hsym s (f i) (f j)) ?_ ?_
  · intro i _ j _ hij
    exact hΦΨ (e i) (he i) (e j) (he j) (e.injective.ne hij)
  · intro i j k hij hjk
    simp only [hc]
    exact hinh i j k hij hjk
  · intro i j k hij hik hjk s s'
    exact havoid (f i) (f j) (f k)
      (f.injective.ne hij) (f.injective.ne hik) (f.injective.ne hjk) s s'

/-- Lemma 4.13: the union of two equivalent sufficiently accurate wide
holes is a hole on an arbitrarily large prescribed set of indices.
The input accuracy is independent of that prescribed set size. -/
theorem exists_hole_union {error ε : ℝ} (herror : 0 < error) (hε : 0 < ε) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ t : ℕ, ∃ N : ℕ,
      ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
        (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
        ∀ (J : Finset I) (Φ Ψ : PairSet I X), N ≤ J.card → A.Wicked μ ε →
        A.Hole μ J Φ ν (1 / 3 + ε) → A.Hole μ J Ψ ν (1 / 3 + ε) →
        Intersects μ J Φ Ψ ε →
        ∃ K : Finset I, K ⊆ J ∧ t ≤ K.card ∧ A.Hole μ K (Φ ∪ Ψ) error (1 / 3 + ε) := by
  obtain ⟨ν, hν, n, hn⟩ := exists_hole_union_obstruction.{u,v} herror hε
  refine ⟨ν, hν, ?_⟩
  intro t
  obtain ⟨N, hN⟩ := exists_homogeneous_hole_density.{u,v} (max t n)
  refine ⟨N, ?_⟩
  intro I instI X instX A μ hμ J Φ Ψ hJ hwicked hΦ hΨ hΦΨ
  obtain ⟨K, hKJ, hK, hgood | hbad⟩ := hN I X A μ J (Φ ∪ Ψ) error hJ
  · refine ⟨K, hKJ, by omega, Hole.of_ordered ?_ hgood⟩
    intro i hi j hj hij
    exact (hΦ.1 i (hKJ hi) j (hKJ hj) hij).trans
      (mass_mono hμ.1 (subset_union_left : Φ i j ⊆ Φ i j ∪ Ψ i j))
  · exact (hn I X A μ hμ K Φ Ψ (by omega) hwicked
      (hΦ.restrict hKJ) (hΨ.restrict hKJ) (hΦΨ.restrict hKJ)
      (fun i hi j hj k hk hij hjk => (hbad i hi j hj k hk hij hjk).le)).elim

end SingletonTransfer.Cherry.PairSystem
