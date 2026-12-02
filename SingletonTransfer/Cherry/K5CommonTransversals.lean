module

public import SingletonTransfer.Cherry.K5DenseFibreBox

/-!
# Common inhabited transversals in several dense relations

Three applications of the common dense-fibre lemma select the three
transversals successively. The selected parameter box works simultaneously
for every constituent and every tuple of parameters. This is the finite
weighted content of Berger--Piga--Reiher--Rödl--Schacht Lemma 3.6.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.K5Averaging

open Finset WeightedKernel Palette

universe v
attribute [local instance] Classical.propDecidable

theorem event_ge_half_of_mean_ge {X : Type v} [Fintype X] {μ f : X → ℝ}
    (hμ : IsProbabilityWeight μ) {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ x, f x ≤ 1) (hm : d ≤ mean μ f) :
    d / 2 ≤ event μ (fun x => d / 2 ≤ f x) := by
  have hp (x : X) : f x ≤ d / 2 + if d / 2 ≤ f x then 1 else 0 := by
    by_cases hx : d / 2 ≤ f x
    · rw [ite_eq_left hx]
      linarith [hf x]
    · rw [ite_eq_right hx]
      exact (lt_of_not_ge hx).le.trans_eq (add_zero _).symm
  have hupper := mean_mono hμ.1 hp
  rw [mean_add, mean_const hμ] at hupper
  change mean μ f ≤ d / 2 + event μ (fun x => d / 2 ≤ f x) at hupper
  linarith

theorem exists_common_inhabited_finite (r t : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (X : Type v) [Fintype X] (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ B : (Fin r → Fin n) → Fin n → Fin n → Fin n → X → X → X → Prop,
        (∀ x k l m, d ≤ mean μ (fun a => mean μ (fun b => event μ (B x k l m a b)))) →
        ∃ eK eL eM : Fin t ↪ Fin n, ∃ eP : Fin r → (Fin t ↪ Fin n),
          ∃ Q R S : Fin t → Fin t → X,
            ∀ x : Fin r → Fin t, ∀ k l m,
              B (fun i => eP i (x i)) (eK k) (eL l) (eM m)
                (Q k l) (R k m) (S l m) := by
  have hd2 : 0 < d / 2 := by positivity
  have hd4 : 0 < d / 4 := by positivity
  obtain ⟨N₃, hN₃pos, _htN₃, hN₃⟩ := exists_common_dense_fibres (r + 1) t hd4
  obtain ⟨N₂, hN₂pos, _hN₃N₂, hN₂⟩ := exists_common_dense_fibres (r + 1) N₃ hd4
  obtain ⟨N₁, hN₁pos, _hN₂N₁, hN₁⟩ := exists_common_dense_fibres (r + 1) N₂ hd2
  refine ⟨N₁, hN₁pos, ?_⟩
  intro n hn X instFinite μ hμ B hB
  let P₁ : (Fin (r + 1) → Fin n) → Fin n → Fin n → X → Prop :=
    fun y k l a => d / 2 ≤ mean μ (fun b => event μ
      (B (fun i => y i.succ) k l (y 0) a b))
  have hP₁ (y : Fin (r + 1) → Fin n) (k l : Fin n) :
      d / 2 ≤ event μ (P₁ y k l) := by
    apply event_ge_half_of_mean_ge hμ hd.le
    · intro a
      have h := mean_mono hμ.1 (fun b => event_le_one hμ
        (B (fun i => y i.succ) k l (y 0) a b))
      simpa only [mean_const hμ] using h
    · exact hB _ _ _ _
  obtain ⟨eK₁, eL₁, eP₁, Q₁, hQ₁⟩ := hN₁ n hn X μ hμ P₁ hP₁
  let B₁ : (Fin r → Fin N₂) → Fin N₂ → Fin N₂ → Fin N₂ → X → X → X → Prop :=
    fun x k l m => B (fun i => eP₁ i.succ (x i)) (eK₁ k) (eL₁ l) (eP₁ 0 m)
  have hfirst (x : Fin r → Fin N₂) (k l m : Fin N₂) :
      d / 2 ≤ mean μ (fun b => event μ (B₁ x k l m (Q₁ k l) b)) := by
    simpa only [P₁, B₁, Fin.cons_zero, Fin.cons_succ] using hQ₁ (Fin.cons m x) k l
  let P₂ : (Fin (r + 1) → Fin N₂) → Fin N₂ → Fin N₂ → X → Prop :=
    fun y k m b => d / 4 ≤ event μ
      (B₁ (fun i => y i.succ) k (y 0) m (Q₁ k (y 0)) b)
  have hP₂ (y : Fin (r + 1) → Fin N₂) (k m : Fin N₂) :
      d / 4 ≤ event μ (P₂ y k m) := by
    have h := event_ge_half_of_mean_ge hμ hd2.le
      (fun b => event_le_one hμ (B₁ (fun i => y i.succ) k (y 0) m (Q₁ k (y 0)) b))
      (hfirst (fun i => y i.succ) k (y 0) m)
    have he : d / 2 / 2 = d / 4 := by ring
    simpa only [he] using h
  obtain ⟨eK₂, eM₂, eP₂, R₂, hR₂⟩ := hN₂ N₂ le_rfl X μ hμ P₂ hP₂
  let B₂ : (Fin r → Fin N₃) → Fin N₃ → Fin N₃ → Fin N₃ → X → X → X → Prop :=
    fun x k l m => B₁ (fun i => eP₂ i.succ (x i)) (eK₂ k) (eP₂ 0 l) (eM₂ m)
  let Q₂ (k l : Fin N₃) := Q₁ (eK₂ k) (eP₂ 0 l)
  have hsecond (x : Fin r → Fin N₃) (k l m : Fin N₃) :
      d / 4 ≤ event μ (B₂ x k l m (Q₂ k l) (R₂ k m)) := by
    simpa only [P₂, B₂, Q₂, Fin.cons_zero, Fin.cons_succ] using hR₂ (Fin.cons l x) k m
  let P₃ : (Fin (r + 1) → Fin N₃) → Fin N₃ → Fin N₃ → X → Prop :=
    fun y l m => B₂ (fun i => y i.succ) (y 0) l m (Q₂ (y 0) l) (R₂ (y 0) m)
  have hP₃ (y : Fin (r + 1) → Fin N₃) (l m : Fin N₃) :
      d / 4 ≤ event μ (P₃ y l m) := hsecond _ _ _ _
  obtain ⟨eL₃, eM₃, eP₃, S₃, hS₃⟩ := hN₃ N₃ le_rfl X μ hμ P₃ hP₃
  refine ⟨((eP₃ 0).trans eK₂).trans eK₁, (eL₃.trans (eP₂ 0)).trans eL₁,
    (eM₃.trans eM₂).trans (eP₁ 0),
    (fun i => ((eP₃ i.succ).trans (eP₂ i.succ)).trans (eP₁ i.succ)),
    (fun k l => Q₂ (eP₃ 0 k) (eL₃ l)),
    (fun k m => R₂ (eP₃ 0 k) (eM₃ m)), S₃, ?_⟩
  intro x k l m
  simpa only [P₃, B₂, B₁, Fin.cons_zero, Fin.cons_succ, Function.Embedding.trans_apply]
    using hS₃ (Fin.cons k x) l m

end SingletonTransfer.Cherry.K5Averaging
