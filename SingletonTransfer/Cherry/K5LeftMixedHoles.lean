module

public import SingletonTransfer.Cherry.K5MixedNeighbourhoods
public import SingletonTransfer.Cherry.K5MixedLinkConfigurations
public import SingletonTransfer.Cherry.K5CommonTransversalSets

/-! Lemma 4.15: mixed left neighbourhoods of two actual transversals are sparse. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset WeightedKernel K5Averaging Palette

universe u v
attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] {X : Type v} [Fintype X]

theorem intersecting_links_of_ordered_right
    {A : PairSystem I X} {μ : X → ℝ} {J K L M : Finset I}
    {Q R : I → I → X} {ε : ℝ}
    (hK : K ⊆ J) (hL : L ⊆ J) (hM : M ⊆ J)
    (hKL : ∀ i ∈ K, ∀ j ∈ L, i < j) (hLM : ∀ i ∈ L, ∀ j ∈ M, i < j)
    (heq : ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, ∀ l ∈ J,
      i < j → j < k → k < l → ε ≤ mass μ (A.link Q k i j ∩ A.link R l i j)) :
    A.IntersectingLinks μ K L M Q R ε := by
  intro k hk l hl i hi j hj hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact heq i (hK hi) j (hK hj) k (hL hk) l (hM hl) hij (hKL j hj k hk) (hLM k hk l hl)
  · rw [(A.link Q k).symmetric i j, (A.link R l).symmetric i j]
    exact heq j (hK hj) i (hK hi) k (hL hk) l (hM hl) hji (hKL i hi k hk) (hLM k hk l hl)

theorem exists_left_mixed_link_sparse (t : ℕ) {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ (J : Finset I) (Q R : I → I → X), N ≤ J.card → A.Wicked μ ε →
      (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, ∀ l ∈ J,
        i < j → j < k → k < l → ε ≤ mass μ (A.link Q k i j ∩ A.link R l i j)) →
      ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧
        ∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, ∀ l ∈ K,
          i < j → j < k → k < l → A.leftMixedMass μ Q R i j k l ≤ ν := by
  obtain ⟨s, hs, hforce⟩ := exists_order_four_mixed_links.{u,v} hε
  obtain ⟨n, _hn, hcommon⟩ := exists_common_inhabited_sets.{u,v} 1 s hν
  obtain ⟨N, hRamsey⟩ := Ramsey.exists_mono_ordered_tuples 4 (max t (4 * n)) Bool
  refine ⟨N, ?_⟩
  intro I instOrder X instFinite A μ hμ J Q R hJ hwicked heq
  obtain ⟨H, hHJ, hcH, c, hmono⟩ := hRamsey I J hJ
    (fun f => decide (ν < A.leftMixedMass μ Q R (f 0) (f 1) (f 2) (f 3)))
  have hcol (i j k l : I) (hi : i ∈ H) (hj : j ∈ H) (hk : k ∈ H) (hl : l ∈ H)
      (hij : i < j) (hjk : j < k) (hkl : k < l) :
      decide (ν < A.leftMixedMass μ Q R i j k l) = c := by
    have h := hmono (fourEmbedding i j k l hij hjk hkl) (by
      intro a
      fin_cases a <;> assumption)
    exact h
  cases c with
  | false =>
    obtain ⟨K, hKH, hcK⟩ := exists_subset_card_eq
      (show t ≤ H.card by rw [hcH]; exact Nat.le_max_left _ _)
    refine ⟨K, hKH.trans hHJ, hcK, ?_⟩
    intro i hi j hj k hk l hl hij hjk hkl
    exact le_of_not_gt (of_decide_eq_false (hcol i j k l
      (hKH hi) (hKH hj) (hKH hk) (hKH hl) hij hjk hkl))
  | true =>
    have hdense (i j k l : I) (hi : i ∈ H) (hj : j ∈ H) (hk : k ∈ H) (hl : l ∈ H)
        (hij : i < j) (hjk : j < k) (hkl : k < l) :
        ν ≤ A.leftMixedMass μ Q R i j k l :=
      (of_decide_eq_true (hcol i j k l hi hj hk hl hij hjk hkl)).le
    obtain ⟨B, hBH, hcB, horder⟩ := Ramsey.exists_ordered_blocks 4 n I H
      (by rw [hcH]; exact Nat.le_max_right _ _)
    let Rel : (Fin 1 → I) → I → I → I → X → X → X → Prop := fun x k l m a b c =>
      a ∈ A.neighbourhood (x 0) k l (Q (x 0) k) (R (x 0) l) ∧
      b ∈ A.neighbourhood (x 0) k m (Q (x 0) k) (R (x 0) m) ∧
      c ∈ A.neighbourhood (x 0) l m (Q (x 0) l) (R (x 0) m) ∧ A.Edge k l m a b c
    have hden : ∀ x, (∀ a : Fin 1, x a ∈ B 0) → ∀ k ∈ B 1, ∀ l ∈ B 2, ∀ m ∈ B 3,
        ν ≤ mean μ (fun a => mean μ (fun b => event μ (Rel x k l m a b))) := by
      intro x hx k hk l hl m hm
      have h := hdense (x 0) k l m (hBH 0 (hx 0)) (hBH 1 hk) (hBH 2 hl) (hBH 3 hm)
        (horder 0 1 (by decide) _ (hx 0) _ hk)
        (horder 1 2 (by decide) _ hk _ hl) (horder 2 3 (by decide) _ hl _ hm)
      convert h using 1
      simp only [leftMixedMass, tripleMass_expansion, Rel, event]
      apply congrArg (mean μ)
      funext a
      apply congrArg (mean μ)
      funext b
      apply congrArg (mean μ)
      funext c
      split_ifs <;> rfl
    obtain ⟨K, L, M, P, hK, hL, hM, hP, hcK, hcL, hcM, hcP, T, U, V, hrel⟩ :=
      hcommon I X μ hμ (B 1) (B 2) (B 3) (fun _ => B 0)
        (by rw [hcB]) (by rw [hcB]) (by rw [hcB]) (fun _ => by rw [hcB]) Rel hden
    let X₀ := P 0
    have hX : X₀ ⊆ B 0 := hP 0
    have hcX : X₀.card = s := hcP 0
    have hXJ : X₀ ⊆ J := hX.trans ((hBH 0).trans hHJ)
    have hKJ : K ⊆ J := hK.trans ((hBH 1).trans hHJ)
    have hLJ : L ⊆ J := hL.trans ((hBH 2).trans hHJ)
    have hMJ : M ⊆ J := hM.trans ((hBH 3).trans hHJ)
    have hXK : ∀ x ∈ X₀, ∀ k ∈ K, x < k :=
      fun x hx k hk => horder 0 1 (by decide) x (hX hx) k (hK hk)
    have hXL : ∀ x ∈ X₀, ∀ l ∈ L, x < l :=
      fun x hx l hl => horder 0 2 (by decide) x (hX hx) l (hL hl)
    have hXM : ∀ x ∈ X₀, ∀ m ∈ M, x < m :=
      fun x hx m hm => horder 0 3 (by decide) x (hX hx) m (hM hm)
    have hKL : ∀ k ∈ K, ∀ l ∈ L, k < l :=
      fun k hk l hl => horder 1 2 (by decide) k (hK hk) l (hL hl)
    have hKM : ∀ k ∈ K, ∀ m ∈ M, k < m :=
      fun k hk m hm => horder 1 3 (by decide) k (hK hk) m (hM hm)
    have hLM : ∀ l ∈ L, ∀ m ∈ M, l < m :=
      fun l hl m hm => horder 2 3 (by decide) l (hL hl) m (hM hm)
    have disj {C D : Finset I} (h : ∀ i ∈ C, ∀ j ∈ D, i < j) : Disjoint C D :=
      disjoint_left.mpr (fun i hi hj => (lt_irrefl i) (h i hi i hj))
    obtain ⟨x₀, hx₀⟩ := card_pos.mp (show 0 < X₀.card by omega)
    obtain ⟨k₀, hk₀⟩ := card_pos.mp (show 0 < K.card by omega)
    obtain ⟨l₀, hl₀⟩ := card_pos.mp (show 0 < L.card by omega)
    obtain ⟨m₀, hm₀⟩ := card_pos.mp (show 0 < M.card by omega)
    have hconfig (x : I) (hx : x ∈ X₀) (k : I) (hk : k ∈ K)
        (l : I) (hl : l ∈ L) (m : I) (hm : m ∈ M) :
        Rel (fun _ => x) k l m (T k l) (U k m) (V l m) :=
      hrel (fun _ => x) (fun a => by fin_cases a; exact hx) k hk l hl m hm
    have hQRT : A.Inhabited X₀ K L Q R T := by
      intro x hx k hk l hl
      exact (mem_neighbourhood A _ _ _ _ _ _).mp (hconfig x hx k hk l hl m₀ hm₀).1
    have hQRU : A.Inhabited X₀ K M Q R U := by
      intro x hx k hk m hm
      exact (mem_neighbourhood A _ _ _ _ _ _).mp (hconfig x hx k hk l₀ hl₀ m hm).2.1
    have hQRV : A.Inhabited X₀ L M Q R V := by
      intro x hx l hl m hm
      exact (mem_neighbourhood A _ _ _ _ _ _).mp (hconfig x hx k₀ hk₀ l hl m hm).2.2.1
    have hTUV : A.Inhabited K L M T U V := by
      intro k hk l hl m hm
      exact (hconfig x₀ hx₀ k hk l hl m hm).2.2.2
    exact (hwicked.2 (hforce I X A μ hμ X₀ K L M Q R T U V
      (by omega) (by omega) (by omega) (by omega)
      (disj hXK) (disj hXL) (disj hXM) (disj hKL) (disj hKM) (disj hLM)
      hwicked.1 hQRT hQRU hQRV hTUV
      (intersecting_links_of_ordered_right hXJ hKJ hLJ hXK hKL heq)
      (intersecting_links_of_ordered_right hXJ hKJ hMJ hXK hKM heq)
      (intersecting_links_of_ordered_right hXJ hLJ hMJ hXL hLM heq))).elim

end SingletonTransfer.Cherry.PairSystem
