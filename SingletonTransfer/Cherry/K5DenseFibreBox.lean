module

public import SingletonTransfer.Weighted.DenseBox
public import SingletonTransfer.Weighted.FiniteRounding
public import SingletonTransfer.Cherry.K5Averaging

/-! A common choice from dense fibres over a large parameter box.
The choice bound precedes the alphabet and the probability law. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.K5Averaging

open Finset WeightedKernel Palette
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

theorem event_pi_forall {J : Type u} [Fintype J] [DecidableEq J]
    {X : J → Type v} [∀ j, Fintype (X j)]
    (μ : ∀ j, X j → ℝ) (P : ∀ j, X j → Prop) :
    event (piWeight μ) (fun x => ∀ j, P j (x j)) = ∏ j, event (μ j) (P j) := by
  unfold event
  calc
    _ = mean (piWeight μ) (fun x => ∏ j, if P j (x j) then (1 : ℝ) else 0) := by
      apply congrArg (mean (piWeight μ))
      funext x
      by_cases hx : ∀ j, P j (x j)
      · rw [ite_eq_left hx]
        symm
        exact Finset.prod_eq_one fun j _ => ite_eq_left (hx j)
      · rw [ite_eq_right hx]
        obtain ⟨j, hj⟩ := not_forall.mp hx
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
    _ = _ := mean_pi_product μ (fun j x => if P j x then 1 else 0)

/-- A weighted version of the averaging-and-dense-box argument in Lemma 3.7. -/
theorem exists_common_fibre_box (r m t : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (X : Type v) [Fintype X] (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ P : (Fin r → Fin n) → Fin m → X → Prop,
        (∀ x j, d ≤ event μ (P x j)) →
        ∃ Q : Fin m → X, ∃ f : Fin r × Fin t ↪ Fin n,
          ∀ a : Fin r → Fin t, ∀ j, P (fun i => f (i, a i)) j (Q j) := by
  obtain ⟨N, hNpos, hN⟩ := exists_dense_box r t (pow_pos hd m)
  refine ⟨N, hNpos, ?_⟩
  intro n hn X instFinite μ hμ P hP
  have hnpos := hNpos.trans_le hn
  let ν := piWeight (fun _ : Fin r => uniformFinWeight n)
  have hν : IsProbabilityWeight ν :=
    isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformFinWeight hnpos)
  let κ := piWeight (fun _ : Fin m => μ)
  have hκ : IsProbabilityWeight κ := isProbabilityWeight_pi (fun _ => hμ)
  have hpoint (x : Fin r → Fin n) :
      d ^ m ≤ event κ (fun Q => ∀ j, P x j (Q j)) := by
    rw [event_pi_forall]
    calc
      d ^ m = ∏ _j : Fin m, d := by simp
      _ ≤ ∏ j : Fin m, event μ (P x j) :=
        Finset.prod_le_prod₀ (fun _ _ => hd.le) (fun j _ => hP x j)
  obtain ⟨Q, _hQpos, hQ⟩ := exists_column_event_ge hν hκ
    (fun x Q => ∀ j, P x j (Q j)) hpoint
  let R : Finset (Fin r → Fin n) := univ.filter (fun x => ∀ j, P x j (Q j))
  have hmean : d ^ m ≤ mean ν (WeightedKernel.indicator R) := by
    have he : event ν (fun x => ∀ j, P x j (Q j)) =
        mean ν (WeightedKernel.indicator R) := by
      unfold event
      apply congrArg (mean ν)
      funext x
      by_cases hx : ∀ j, P x j (Q j)
      · simp [WeightedKernel.indicator, R, hx]
      · simp [WeightedKernel.indicator, R, hx]
    exact hQ.trans_eq he
  rw [mean_uniform_indicator] at hmean
  have hR : d ^ m * (n : ℝ) ^ r ≤ (R.card : ℝ) :=
    (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hnpos) r)).mp hmean
  obtain ⟨f, hf⟩ := hN n hn R hR
  refine ⟨Q, f, ?_⟩
  intro a j
  exact (Finset.mem_filter.mp (hf a)).2 j

/-- Dense sets attached to every pair admit one common transversal on
large independent parameter subboxes. The pair indices are separate copies
of the same ordinal and need not be disjoint subsets of one ambient type. -/
theorem exists_common_dense_fibres (r t : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, 0 < N ∧ t ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (X : Type v) [Fintype X] (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ P : (Fin r → Fin n) → Fin n → Fin n → X → Prop,
        (∀ x k l, d ≤ event μ (P x k l)) →
        ∃ eK eL : Fin t ↪ Fin n, ∃ eP : Fin r → (Fin t ↪ Fin n),
          ∃ Q : Fin t → Fin t → X,
            ∀ a : Fin r → Fin t, ∀ k l,
              P (fun i => eP i (a i)) (eK k) (eL l) (Q k l) := by
  obtain ⟨N, hNpos, hN⟩ := exists_common_fibre_box r (t * t) t hd
  refine ⟨max N t, hNpos.trans_le (le_max_left _ _), le_max_right _ _, ?_⟩
  intro n hn X instFinite μ hμ P hP
  have htn : t ≤ n := (le_max_right _ _).trans hn
  let e : Fin t ↪ Fin n := (Fin.castLEOrderEmb htn).toEmbedding
  let P' : (Fin r → Fin n) → Fin (t * t) → X → Prop :=
    fun x j => P x (e (finProdFinEquiv.symm j).1) (e (finProdFinEquiv.symm j).2)
  obtain ⟨Q, f, hf⟩ := hN n ((le_max_left _ _).trans hn) X μ hμ P'
    (fun x j => hP x _ _)
  let eP (i : Fin r) : Fin t ↪ Fin n :=
    ⟨fun a => f (i, a), fun _ _ he => congrArg Prod.snd (f.injective he)⟩
  refine ⟨e, e, eP, fun k l => Q (finProdFinEquiv (k, l)), ?_⟩
  intro a k l
  change P (fun i => f (i, a i)) (e k) (e l) (Q (finProdFinEquiv (k, l)))
  simpa only [P', Equiv.symm_apply_apply] using hf a (finProdFinEquiv (k, l))

end SingletonTransfer.Cherry.K5Averaging
