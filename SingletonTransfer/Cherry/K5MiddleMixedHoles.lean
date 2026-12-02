module

public import SingletonTransfer.Cherry.K5MixedNeighbourhoods
public import SingletonTransfer.Cherry.K5MiddleLinkConfigurations
public import SingletonTransfer.Cherry.K5CommonTransversalSets

/-! Lemma 4.16: mixed middle neighbourhoods of actual transversals are sparse. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset WeightedKernel K5Averaging Palette

universe u v
attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] {X : Type v} [Fintype X]

theorem intersecting_links_of_ordered_middle
    {A : PairSystem I X} {μ : X → ℝ} {J K L M : Finset I}
    {Q S : I → I → X} {ε : ℝ}
    (hK : K ⊆ J) (hL : L ⊆ J) (hM : M ⊆ J)
    (hLK : ∀ i ∈ L, ∀ j ∈ K, i < j) (hKM : ∀ i ∈ K, ∀ j ∈ M, i < j)
    (heq : ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, ∀ l ∈ J,
      i < j → j < k → k < l →
      ε ≤ mass μ (A.link (fun a b => Q b a) i j k ∩ A.link S l j k)) :
    A.IntersectingLinks μ K L M (fun a b => Q b a) S ε := by
  intro k hk l hl i hi j hj hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact heq k (hL hk) i (hK hi) j (hK hj) l (hM hl)
      (hLK k hk i hi) hij (hKM j hj l hl)
  · rw [(A.link (fun a b => Q b a) k).symmetric i j, (A.link S l).symmetric i j]
    exact heq k (hL hk) j (hK hj) i (hK hi) l (hM hl)
      (hLK k hk j hj) hji (hKM i hi l hl)

theorem intersecting_links_of_ordered_left
    {A : PairSystem I X} {μ : X → ℝ} {J K L M : Finset I}
    {S : I → I → X} {ε : ℝ}
    (hK : K ⊆ J) (hL : L ⊆ J) (hM : M ⊆ J)
    (hLM : ∀ i ∈ L, ∀ j ∈ M, i < j) (hMK : ∀ i ∈ M, ∀ j ∈ K, i < j)
    (heq : ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, ∀ l ∈ J,
      i < j → j < k → k < l →
      ε ≤ mass μ (A.link (fun a b => S b a) i k l ∩ A.link (fun a b => S b a) j k l)) :
    A.IntersectingLinks μ K L M (fun a b => S b a) (fun a b => S b a) ε := by
  intro k hk l hl i hi j hj hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact heq k (hL hk) l (hM hl) i (hK hi) j (hK hj)
      (hLM k hk l hl) (hMK l hl i hi) hij
  · rw [(A.link (fun a b => S b a) k).symmetric i j,
      (A.link (fun a b => S b a) l).symmetric i j]
    exact heq k (hL hk) l (hM hl) j (hK hj) i (hK hi)
      (hLM k hk l hl) (hMK l hl j hj) hji

theorem exists_middle_mixed_link_sparse (t : ℕ) {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ (J : Finset I) (Q S : I → I → X), N ≤ J.card → A.Wicked μ ε →
      (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, ∀ l ∈ J,
        i < j → j < k → k < l →
        ε ≤ mass μ (A.link (fun a b => Q b a) i j k ∩ A.link S l j k)) →
      (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, ∀ l ∈ J,
        i < j → j < k → k < l →
        ε ≤ mass μ (A.link (fun a b => S b a) i k l ∩ A.link (fun a b => S b a) j k l)) →
      ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧
        ∀ i ∈ K, ∀ x ∈ K, ∀ j ∈ K, ∀ y ∈ K, ∀ k ∈ K,
          i < x → x < j → j < y → y < k → A.middleMixedMass μ Q S i x j y k ≤ ν := by
  obtain ⟨s, hs, hforce⟩ := exists_order_middle_mixed_links.{u,v} hε
  obtain ⟨n, _hn, hcommon⟩ := exists_common_inhabited_sets.{u,v} 2 s hν
  obtain ⟨N, hRamsey⟩ := Ramsey.exists_mono_ordered_tuples 5 (max t (5 * n)) Bool
  refine ⟨N, ?_⟩
  intro I instOrder X instFinite A μ hμ J Q S hJ hwicked hQS hSS
  obtain ⟨H, hHJ, hcH, c, hmono⟩ := hRamsey I J hJ
    (fun f => decide (ν < A.middleMixedMass μ Q S (f 0) (f 1) (f 2) (f 3) (f 4)))
  have hcol (i x j y k : I) (hi : i ∈ H) (hx : x ∈ H) (hj : j ∈ H)
      (hy : y ∈ H) (hk : k ∈ H) (hix : i < x) (hxj : x < j) (hjy : j < y) (hyk : y < k) :
      decide (ν < A.middleMixedMass μ Q S i x j y k) = c := by
    have h := hmono (fiveEmbedding i x j y k hix hxj hjy hyk) (by
      intro a
      fin_cases a <;> assumption)
    exact h
  cases c with
  | false =>
    obtain ⟨K, hKH, hcK⟩ := exists_subset_card_eq
      (show t ≤ H.card by rw [hcH]; exact Nat.le_max_left _ _)
    refine ⟨K, hKH.trans hHJ, hcK, ?_⟩
    intro i hi x hx j hj y hy k hk hix hxj hjy hyk
    exact le_of_not_gt (of_decide_eq_false (hcol i x j y k
      (hKH hi) (hKH hx) (hKH hj) (hKH hy) (hKH hk) hix hxj hjy hyk))
  | true =>
    have hdense (i x j y k : I) (hi : i ∈ H) (hx : x ∈ H) (hj : j ∈ H)
        (hy : y ∈ H) (hk : k ∈ H) (hix : i < x) (hxj : x < j) (hjy : j < y) (hyk : y < k) :
        ν ≤ A.middleMixedMass μ Q S i x j y k :=
      (of_decide_eq_true (hcol i x j y k hi hx hj hy hk hix hxj hjy hyk)).le
    obtain ⟨B, hBH, hcB, horder⟩ := Ramsey.exists_ordered_blocks 5 n I H
      (by rw [hcH]; exact Nat.le_max_right _ _)
    let P₀ : Fin 2 → Finset I := ![B 1, B 3]
    let Rel : (Fin 2 → I) → I → I → I → X → X → X → Prop := fun x k l m a b c =>
      a ∈ A.neighbourhood (x 0) k l (Q k (x 0)) (S (x 0) l) ∧
      b ∈ A.neighbourhood (x 0) k m (Q k (x 0)) (S (x 0) m) ∧
      c ∈ A.neighbourhood (x 1) l m (Q l (x 1)) (S (x 1) m) ∧ A.Edge k l m a b c
    have hden : ∀ x, (∀ a : Fin 2, x a ∈ P₀ a) →
        ∀ k ∈ B 0, ∀ l ∈ B 2, ∀ m ∈ B 4,
          ν ≤ mean μ (fun a => mean μ (fun b => event μ (Rel x k l m a b))) := by
      intro x hx k hk l hl m hm
      have hx₀ : x 0 ∈ B 1 := hx 0
      have hx₁ : x 1 ∈ B 3 := hx 1
      have h := hdense k (x 0) l (x 1) m
        (hBH 0 hk) (hBH 1 hx₀) (hBH 2 hl) (hBH 3 hx₁) (hBH 4 hm)
        (horder 0 1 (by decide) _ hk _ hx₀) (horder 1 2 (by decide) _ hx₀ _ hl)
        (horder 2 3 (by decide) _ hl _ hx₁) (horder 3 4 (by decide) _ hx₁ _ hm)
      convert h using 1
      simp only [middleMixedMass, tripleMass_expansion, Rel, event]
      apply congrArg (mean μ)
      funext a
      apply congrArg (mean μ)
      funext b
      apply congrArg (mean μ)
      funext c
      split_ifs <;> rfl
    obtain ⟨K, L, M, P, hK, hL, hM, hP, hcK, hcL, hcM, hcP, T, U, V, hrel⟩ :=
      hcommon I X μ hμ (B 0) (B 2) (B 4) P₀
        (by rw [hcB]) (by rw [hcB]) (by rw [hcB])
        (fun a => by
          fin_cases a
          · change n ≤ (B 1).card
            rw [hcB]
          · change n ≤ (B 3).card
            rw [hcB]) Rel hden
    let X₀ := P 0
    let Y₀ := P 1
    have hX : X₀ ⊆ B 1 := hP 0
    have hY : Y₀ ⊆ B 3 := hP 1
    have hcX : X₀.card = s := hcP 0
    have hcY : Y₀.card = s := hcP 1
    have hXJ : X₀ ⊆ J := hX.trans ((hBH 1).trans hHJ)
    have hYJ : Y₀ ⊆ J := hY.trans ((hBH 3).trans hHJ)
    have hKJ : K ⊆ J := hK.trans ((hBH 0).trans hHJ)
    have hLJ : L ⊆ J := hL.trans ((hBH 2).trans hHJ)
    have hMJ : M ⊆ J := hM.trans ((hBH 4).trans hHJ)
    have hKX : ∀ k ∈ K, ∀ x ∈ X₀, k < x :=
      fun k hk x hx => horder 0 1 (by decide) k (hK hk) x (hX hx)
    have hXL : ∀ x ∈ X₀, ∀ l ∈ L, x < l :=
      fun x hx l hl => horder 1 2 (by decide) x (hX hx) l (hL hl)
    have hXM : ∀ x ∈ X₀, ∀ m ∈ M, x < m :=
      fun x hx m hm => horder 1 4 (by decide) x (hX hx) m (hM hm)
    have hXY : ∀ x ∈ X₀, ∀ y ∈ Y₀, x < y :=
      fun x hx y hy => horder 1 3 (by decide) x (hX hx) y (hY hy)
    have hKL : ∀ k ∈ K, ∀ l ∈ L, k < l :=
      fun k hk l hl => horder 0 2 (by decide) k (hK hk) l (hL hl)
    have hKM : ∀ k ∈ K, ∀ m ∈ M, k < m :=
      fun k hk m hm => horder 0 4 (by decide) k (hK hk) m (hM hm)
    have hLM : ∀ l ∈ L, ∀ m ∈ M, l < m :=
      fun l hl m hm => horder 2 4 (by decide) l (hL hl) m (hM hm)
    have hLY : ∀ l ∈ L, ∀ y ∈ Y₀, l < y :=
      fun l hl y hy => horder 2 3 (by decide) l (hL hl) y (hY hy)
    have hYM : ∀ y ∈ Y₀, ∀ m ∈ M, y < m :=
      fun y hy m hm => horder 3 4 (by decide) y (hY hy) m (hM hm)
    have disj {C D : Finset I} (h : ∀ i ∈ C, ∀ j ∈ D, i < j) : Disjoint C D :=
      disjoint_left.mpr (fun i hi hj => (lt_irrefl i) (h i hi i hj))
    obtain ⟨x₀, hx₀⟩ := card_pos.mp (show 0 < X₀.card by omega)
    obtain ⟨y₀, hy₀⟩ := card_pos.mp (show 0 < Y₀.card by omega)
    obtain ⟨k₀, hk₀⟩ := card_pos.mp (show 0 < K.card by omega)
    obtain ⟨l₀, hl₀⟩ := card_pos.mp (show 0 < L.card by omega)
    obtain ⟨m₀, hm₀⟩ := card_pos.mp (show 0 < M.card by omega)
    have hconfig (x : I) (hx : x ∈ X₀) (y : I) (hy : y ∈ Y₀)
        (k : I) (hk : k ∈ K) (l : I) (hl : l ∈ L) (m : I) (hm : m ∈ M) :
        Rel ![x, y] k l m (T k l) (U k m) (V l m) :=
      hrel ![x, y] (fun a => by fin_cases a <;> assumption) k hk l hl m hm
    have hQST : A.Inhabited X₀ K L (fun a b => Q b a) S T := by
      intro x hx k hk l hl
      exact (mem_neighbourhood A _ _ _ _ _ _).mp (hconfig x hx y₀ hy₀ k hk l hl m₀ hm₀).1
    have hQSU : A.Inhabited X₀ K M (fun a b => Q b a) S U := by
      intro x hx k hk m hm
      exact (mem_neighbourhood A _ _ _ _ _ _).mp (hconfig x hx y₀ hy₀ k hk l₀ hl₀ m hm).2.1
    have hQSV : A.Inhabited Y₀ L M (fun a b => Q b a) S V := by
      intro y hy l hl m hm
      exact (mem_neighbourhood A _ _ _ _ _ _).mp (hconfig x₀ hx₀ y hy k₀ hk₀ l hl m hm).2.2.1
    have hTUV : A.Inhabited K L M T U V := by
      intro k hk l hl m hm
      exact (hconfig x₀ hx₀ y₀ hy₀ k hk l hl m hm).2.2.2
    exact (hwicked.2 (hforce I X A μ hμ X₀ K L Y₀ M (fun a b => Q b a) S T U V
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (disj hKX).symm (disj hXL) (disj hXM) (disj hKL) (disj hKM) (disj hLM)
      (disj hLY).symm (disj hYM) hwicked.1 hQST hQSU hQSV hTUV
      (intersecting_links_of_ordered_middle hXJ hKJ hLJ hKX hXL hQS)
      (intersecting_links_of_ordered_middle hXJ hKJ hMJ hKX hXM hQS)
      (intersecting_links_of_ordered_middle hYJ hLJ hMJ hLY hYM hQS)
      (intersecting_links_of_ordered_left hMJ hXJ hYJ hXY hYM hSS))).elim

end SingletonTransfer.Cherry.PairSystem
