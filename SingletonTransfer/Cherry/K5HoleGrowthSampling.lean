module

public import SingletonTransfer.Cherry.K5HoleCleaning
public import SingletonTransfer.Cherry.K5HoleUnion
public import SingletonTransfer.Cherry.K5MixedNeighbourhoods

/-! Actual bad-cherry masses and simultaneous avoidance used in the
hole growth argument of Lemma 4.17. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset K5Averaging Palette WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {X : Type v} [Fintype X]

def OneSidedBadCherry (A : PairSystem I X) (μ : X → ℝ) (Φ Ψ : PairSet I X)
    (γ : ℝ) (i j k : I) (a b : X) : Prop :=
  a ∈ Φ i j ∧ b ∈ Φ i k ∧
    γ ≤ event μ (fun c => A.Edge i j k a b c ∧ c ∉ Ψ j k)

def oneSidedBadMass (A : PairSystem I X) (μ : X → ℝ) (Φ Ψ : PairSet I X)
    (γ : ℝ) (i j k : I) : ℝ :=
  mean μ (fun a => event μ (A.OneSidedBadCherry μ Φ Ψ γ i j k a))

def orderedOneSidedBadMass (A : PairSystem I X) (μ : X → ℝ) (Φ Ψ : PairSet I X)
    (γ : ℝ) (r : Fin 3) (i j k : I) : ℝ :=
  ![A.oneSidedBadMass μ Φ Ψ γ i j k,
    A.oneSidedBadMass μ Φ Ψ γ j i k,
    A.oneSidedBadMass μ Φ Ψ γ k i j] r

def orderedOneSidedBad (A : PairSystem I X) (μ : X → ℝ) (Φ Ψ : PairSet I X)
    (γ : ℝ) (r : Fin 3) (i j k : I) (a b c : X) : Prop :=
  ![A.OneSidedBadCherry μ Φ Ψ γ i j k a b,
    A.OneSidedBadCherry μ Φ Ψ γ j i k a c,
    A.OneSidedBadCherry μ Φ Ψ γ k i j b c] r

def growthCompletionMass (A : PairSystem I X) (μ : X → ℝ) (Φ Ψ : PairSet I X)
    (T : Fin 3 → I → I → X) (r : Fin 3) (i j k : I) : ℝ :=
  ![mass μ (A.neighbourhood i j k (T 2 i j) (T 1 i k) \ (Φ j k ∪ Ψ j k)),
    mass μ (A.neighbourhood j i k (T 2 i j) (T 0 j k) \ (Φ i k ∪ Ψ i k)),
    mass μ (A.neighbourhood k i j (T 1 i k) (T 0 j k) \ (Φ i j ∪ Ψ i j))] r

theorem completion_outside_union_of_bad_nonexceptional (A : PairSystem I X)
    {μ : X → ℝ} (hμ : IsProbabilityWeight μ) (Φ Ψ : PairSet I X)
    {γ : ℝ} (i j k : I) (a b : X)
    (hbad : A.OneSidedBadCherry μ Φ Ψ γ i j k a b)
    (havoid : ¬ A.Exceptional μ Φ (γ / 2) i j k a b) :
    γ / 2 ≤ mass μ (A.neighbourhood i j k a b \ (Φ j k ∪ Ψ j k)) := by
  have hsmall : event μ (fun c => c ∈ Φ j k ∧ A.Edge i j k a b c) < γ / 2 :=
    lt_of_not_ge (fun h => havoid ⟨hbad.1, hbad.2.1, h⟩)
  have h : event μ (fun c => A.Edge i j k a b c ∧ c ∉ Ψ j k) ≤
    mass μ (A.neighbourhood i j k a b \ (Φ j k ∪ Ψ j k)) +
      event μ (fun c => c ∈ Φ j k ∧ A.Edge i j k a b c) := by
    rw [event, event, ← mean_indicator, ← mean_add]
    apply mean_mono hμ.1
    intro c
    by_cases he : A.Edge i j k a b c <;> by_cases hΦ : c ∈ Φ j k <;>
      by_cases hΨ : c ∈ Ψ j k <;> simp [indicator, he, hΦ, hΨ]
  have hb := hbad.2.2
  linarith

theorem badCherry_mass_le_oneSided_sum (A : PairSystem I X)
    {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (Φ Ψ : PairSet I X)
    (γ : ℝ) (i j k : I) :
    mean μ (fun a => event μ (A.BadCherry μ Φ Ψ γ i j k a)) ≤
      A.oneSidedBadMass μ Φ Ψ γ i j k + A.oneSidedBadMass μ Ψ Φ γ i j k := by
  unfold oneSidedBadMass event
  rw [← mean_add]
  apply mean_mono hμ
  intro a
  rw [← mean_add]
  apply mean_mono hμ
  intro b
  unfold BadCherry OneSidedBadCherry
  split_ifs <;> simp_all

theorem badCherry_mass_dichotomy (A : PairSystem I X)
    {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (Φ Ψ : PairSet I X)
    (γ : ℝ) (i j k : I) {d : ℝ}
    (h : d < mean μ (fun a => event μ (A.BadCherry μ Φ Ψ γ i j k a))) :
    d / 2 < A.oneSidedBadMass μ Φ Ψ γ i j k ∨
      d / 2 < A.oneSidedBadMass μ Ψ Φ γ i j k := by
  have hu := A.badCherry_mass_le_oneSided_sum hμ Φ Ψ γ i j k
  by_cases hp : d / 2 < A.oneSidedBadMass μ Φ Ψ γ i j k
  · exact Or.inl hp
  · exact Or.inr (by linarith)

private theorem triple_event_pair_factor (μ : X → ℝ) (P : X → X → Prop) (S : Finset X) :
    mean μ (fun a => mean μ (fun b => event μ (fun c => P a b ∧ c ∈ S))) =
      (mean μ (fun a => event μ (P a))) * mass μ S := by
  have hp (a b : X) : event μ (fun c => P a b ∧ c ∈ S) =
      (if P a b then (1 : ℝ) else 0) * mass μ S := by
    by_cases hP : P a b
    · simpa only [hP, true_and, ite_true, one_mul] using event_mem_finset μ S
    · simp only [hP, false_and, ite_false, zero_mul, event, mean, mul_zero, sum_const_zero]
  simp_rw [hp]
  simp only [mean_mul_const, event]

private theorem triple_event_middle_factor (μ : X → ℝ) (P : X → X → Prop) (S : Finset X) :
    mean μ (fun a => mean μ (fun b => event μ (fun c => P a c ∧ b ∈ S))) =
      (mean μ (fun a => event μ (P a))) * mass μ S := by
  have he : mean μ (fun a => mean μ (fun b => event μ (fun c => P a c ∧ b ∈ S))) =
      mean μ (fun a => mean μ (fun c => event μ (fun b => P a c ∧ b ∈ S))) := by
    apply congrArg (mean μ)
    funext a
    exact mean_swap μ μ _
  exact he.trans (triple_event_pair_factor μ P S)

private theorem triple_event_last_factor (μ : X → ℝ) (P : X → X → Prop) (S : Finset X) :
    mean μ (fun a => mean μ (fun b => event μ (fun c => P b c ∧ a ∈ S))) =
      (mean μ (fun b => event μ (P b))) * mass μ S := by
  calc
    _ = mean μ (fun b => mean μ (fun a => event μ (fun c => P b c ∧ a ∈ S))) :=
      mean_swap μ μ _
    _ = _ := triple_event_middle_factor μ P S

theorem ordered_bad_trial_mass_lower (A : PairSystem I X) {μ : X → ℝ}
    (_hμ : IsProbabilityWeight μ) (Φ Ψ : PairSet I X) (γ : ℝ) (r : Fin 3)
    (i j k : I) {d : ℝ} (hd : 0 ≤ d)
    (hij : (1 : ℝ) / 3 ≤ mass μ (Φ i j))
    (hik : (1 : ℝ) / 3 ≤ mass μ (Φ i k))
    (hjk : (1 : ℝ) / 3 ≤ mass μ (Φ j k))
    (hbad : d ≤ A.orderedOneSidedBadMass μ Φ Ψ γ r i j k) :
    d / 3 ≤ mean μ (fun a => mean μ (fun b => event μ (fun c =>
      (a ∈ Φ i j ∧ b ∈ Φ i k ∧ c ∈ Φ j k) ∧
        A.orderedOneSidedBad μ Φ Ψ γ r i j k a b c))) := by
  have hfactor (massBad massDummy : ℝ) (hb : d ≤ massBad) (hs : 1 / 3 ≤ massDummy) :
      d / 3 ≤ massBad * massDummy := by
    calc
      d / 3 = d * (1 / 3) := by ring
      _ ≤ massBad * (1 / 3) := mul_le_mul_of_nonneg_right hb (by norm_num)
      _ ≤ massBad * massDummy := mul_le_mul_of_nonneg_left hs (hd.trans hb)
  fin_cases r <;> simp only [orderedOneSidedBadMass, orderedOneSidedBad,
    Matrix.cons_val_zero', Matrix.cons_val_succ'] at hbad ⊢
  · have he : mean μ (fun a => mean μ (fun b => event μ (fun c =>
        (a ∈ Φ i j ∧ b ∈ Φ i k ∧ c ∈ Φ j k) ∧
          A.OneSidedBadCherry μ Φ Ψ γ i j k a b))) =
        A.oneSidedBadMass μ Φ Ψ γ i j k * mass μ (Φ j k) := by
      convert triple_event_pair_factor μ (A.OneSidedBadCherry μ Φ Ψ γ i j k) (Φ j k) using 1
      · apply congrArg (mean μ)
        funext a
        apply congrArg (mean μ)
        funext b
        apply event_congr
        intro c
        simp only [OneSidedBadCherry]
        tauto
      · rfl
    rw [he]
    exact hfactor _ _ hbad hjk
  · have he : mean μ (fun a => mean μ (fun b => event μ (fun c =>
        (a ∈ Φ i j ∧ b ∈ Φ i k ∧ c ∈ Φ j k) ∧
          A.OneSidedBadCherry μ Φ Ψ γ j i k a c))) =
        A.oneSidedBadMass μ Φ Ψ γ j i k * mass μ (Φ i k) := by
      convert triple_event_middle_factor μ (A.OneSidedBadCherry μ Φ Ψ γ j i k) (Φ i k) using 1
      · apply congrArg (mean μ)
        funext a
        apply congrArg (mean μ)
        funext b
        apply event_congr
        intro c
        simp only [OneSidedBadCherry, Φ.symmetric j i]
        tauto
      · rfl
    rw [he]
    exact hfactor _ _ hbad hik
  · have he : mean μ (fun a => mean μ (fun b => event μ (fun c =>
        (a ∈ Φ i j ∧ b ∈ Φ i k ∧ c ∈ Φ j k) ∧
          A.OneSidedBadCherry μ Φ Ψ γ k i j b c))) =
        A.oneSidedBadMass μ Φ Ψ γ k i j * mass μ (Φ i j) := by
      convert triple_event_last_factor μ (A.OneSidedBadCherry μ Φ Ψ γ k i j) (Φ i j) using 1
      · apply congrArg (mean μ)
        funext a
        apply congrArg (mean μ)
        funext b
        apply event_congr
        intro c
        simp only [OneSidedBadCherry, Φ.symmetric k i, Φ.symmetric k j]
        tauto
      · rfl
    rw [he]
    exact hfactor _ _ hbad hij

/-- Sampling in one fixed bad-cherry orientation. The interior, spaced
index set ensures that every coordinate of every transversal lies in
the designated hole, including pairs near the ends of the order. -/
theorem exists_inside_avoiding_bad_transversals (t : ℕ) {d γ ε : ℝ}
    (hd : 0 < d) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ N : ℕ,
      ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
        (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
        ∀ (J : Finset I) (Φ Ψ : PairSet I X) (r : Fin 3), N ≤ J.card →
        A.Hole μ J Φ ν (1 / 3 + ε) →
        (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i < j → j < k →
          d ≤ A.orderedOneSidedBadMass μ Φ Ψ γ r i j k) →
        ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧
          ∃ T : Fin 3 → I → I → X, (∀ s i j, T s i j = T s j i) ∧
            (∀ s i, i ∈ K → ∀ j ∈ K, i ≠ j → T s i j ∈ Φ i j) ∧
            (∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, i < j → j < k →
              γ / 2 ≤ A.growthCompletionMass μ Φ Ψ T r i j k) ∧
            (∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, i ≠ j → i ≠ k → j ≠ k → ∀ s s',
              ¬ A.Exceptional μ Φ (γ / 2) i j k (T s i j) (T s' i k)) := by
  classical
  obtain ⟨m, τ, hτ, hsample⟩ := exists_avoiding_ordered_transversals.{v}
    (2 * t + 3) (by omega) (by positivity : 0 < d / 3)
  refine ⟨τ * γ / 2, by positivity, m, ?_⟩
  intro I instI X instX A μ hμ J Φ Ψ r hJ hΦ hbad
  let g : Fin m ↪o I := (Fin.castLEOrderEmb hJ).trans (J.orderEmbOfFin rfl)
  have hg (i : Fin m) : g i ∈ J := J.orderEmbOfFin_mem rfl (Fin.castLE hJ i)
  let B : Fin m → Fin m → Fin m → X → X → X → Prop := fun i j k a b c =>
    (a ∈ Φ (g i) (g j) ∧ b ∈ Φ (g i) (g k) ∧ c ∈ Φ (g j) (g k)) ∧
      A.orderedOneSidedBad μ Φ Ψ γ r (g i) (g j) (g k) a b c
  let bad : Fin m → Fin m → Fin m → X → X → Prop := fun i j k a b =>
    A.Exceptional μ Φ (γ / 2) (g i) (g j) (g k) a b
  have hden : ∀ i j k, i < j → j < k →
      d / 3 ≤ mean μ (fun a => mean μ (fun b => event μ (B i j k a b))) := by
    intro i j k hij hjk
    have hi : (1 : ℝ) / 3 ≤ mass μ (Φ (g i) (g j)) :=
      (show (1 : ℝ) / 3 ≤ 1 / 3 + ε by linarith).trans
        (hΦ.1 (g i) (hg i) (g j) (hg j) (g.injective.ne hij.ne))
    have hj : (1 : ℝ) / 3 ≤ mass μ (Φ (g i) (g k)) :=
      (show (1 : ℝ) / 3 ≤ 1 / 3 + ε by linarith).trans
        (hΦ.1 (g i) (hg i) (g k) (hg k) (g.injective.ne (hij.trans hjk).ne))
    have hk : (1 : ℝ) / 3 ≤ mass μ (Φ (g j) (g k)) :=
      (show (1 : ℝ) / 3 ≤ 1 / 3 + ε by linarith).trans
        (hΦ.1 (g j) (hg j) (g k) (hg k) (g.injective.ne hjk.ne))
    exact A.ordered_bad_trial_mass_lower hμ Φ Ψ γ r (g i) (g j) (g k) hd.le hi hj hk
      (hbad (g i) (hg i) (g j) (hg j) (g k) (hg k) (g.strictMono hij) (g.strictMono hjk))
  have hav : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      mean μ (fun a => event μ (bad i j k a)) ≤ τ := by
    intro i j k hij hik hjk
    have h := hΦ.exceptional_event_le hμ (by positivity : 0 < γ / 2)
      (hg i) (hg j) (hg k) (g.injective.ne hij) (g.injective.ne hik) (g.injective.ne hjk)
    rw [event_pair] at h
    have he : (τ * γ / 2) / (γ / 2) = τ := by field_simp [hγ.ne']
    exact h.trans_eq he
  obtain ⟨f, T₀, hsym₀, hrel, havoid₀⟩ := hsample X μ hμ B bad hden hav
  let odd : Fin t ↪o Fin (2 * t + 3) := OrderEmbedding.ofStrictMono
    (fun i => ⟨2 * i.val + 1, by omega⟩) (by
      intro a b hab
      change 2 * a.val + 1 < 2 * b.val + 1
      omega)
  let lo : Fin (2 * t + 3) := ⟨0, by omega⟩
  let top : Fin (2 * t + 3) := ⟨2 * t + 2, by omega⟩
  let mid (a : Fin t) : Fin (2 * t + 3) := ⟨2 * a.val + 2, by omega⟩
  have hlo (a : Fin t) : lo < odd a := by change 0 < 2 * a.val + 1; omega
  have htop (a : Fin t) : odd a < top := by change 2 * a.val + 1 < 2 * t + 2; omega
  have hmid₁ (a : Fin t) : odd a < mid a := by change 2 * a.val + 1 < 2 * a.val + 2; omega
  have hmid₂ (a b : Fin t) (hab : a < b) : mid a < odd b := by
    change 2 * a.val + 2 < 2 * b.val + 1
    omega
  let : Nonempty (Fin m) := ⟨f lo⟩
  let inv : I → Fin m := Function.invFun g
  have hinv (i : Fin m) : inv (g i) = i := Function.leftInverse_invFun g.injective i
  let T : Fin 3 → I → I → X := fun s i j => T₀ s (inv i) (inv j)
  have heval (s : Fin 3) (i j : Fin (2 * t + 3)) :
      T s (g (f i)) (g (f j)) = T₀ s (f i) (f j) := by simp only [T, hinv]
  have hsym (s : Fin 3) (i j : I) : T s i j = T s j i := hsym₀ s (inv i) (inv j)
  let e : Fin t ↪o I := (odd.trans f).trans g
  let K : Finset I := univ.map e.toEmbedding
  have hKJ : K ⊆ J := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact hg (f (odd a))
  have hK : K.card = t := by simp only [K, card_map, card_univ, Fintype.card_fin]
  have hpair (s : Fin 3) (a b : Fin t) (hab : a < b) : T s (e a) (e b) ∈ Φ (e a) (e b) := by
    change T s (g (f (odd a))) (g (f (odd b))) ∈ Φ (g (f (odd a))) (g (f (odd b)))
    rw [heval]
    fin_cases s
    · exact (hrel lo (odd a) (odd b) (hlo a) (odd.strictMono hab)).1.2.2
    · exact (hrel (odd a) (mid a) (odd b) (hmid₁ a) (hmid₂ a b hab)).1.2.1
    · exact (hrel (odd a) (odd b) top (odd.strictMono hab) (htop b)).1.1
  have hmember : ∀ s i, i ∈ K → ∀ j ∈ K, i ≠ j → T s i j ∈ Φ i j := by
    intro s i hi j hj hij
    obtain ⟨a, _, rfl⟩ := mem_map.mp hi
    obtain ⟨b, _, rfl⟩ := mem_map.mp hj
    have hab : a ≠ b := fun h => hij (congrArg e h)
    rcases lt_or_gt_of_ne hab with hab | hba
    · exact hpair s a b hab
    · rw [hsym s (e.toEmbedding a) (e.toEmbedding b),
        Φ.symmetric (e.toEmbedding a) (e.toEmbedding b)]
      exact hpair s b a hba
  have havoidAt (i j k : Fin (2 * t + 3)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (s s' : Fin 3) :
      ¬ A.Exceptional μ Φ (γ / 2) (g (f i)) (g (f j)) (g (f k))
        (T s (g (f i)) (g (f j))) (T s' (g (f i)) (g (f k))) := by
    rw [heval, heval]
    exact havoid₀ (f i) (f j) (f k)
      (f.injective.ne hij) (f.injective.ne hik) (f.injective.ne hjk) s s'
  have havoid : ∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, i ≠ j → i ≠ k → j ≠ k → ∀ s s',
      ¬ A.Exceptional μ Φ (γ / 2) i j k (T s i j) (T s' i k) := by
    intro i hi j hj k hk hij hik hjk s s'
    obtain ⟨a, _, rfl⟩ := mem_map.mp hi
    obtain ⟨b, _, rfl⟩ := mem_map.mp hj
    obtain ⟨c, _, rfl⟩ := mem_map.mp hk
    exact havoidAt (odd a) (odd b) (odd c)
      (odd.injective.ne (fun h => hij (congrArg e h)))
      (odd.injective.ne (fun h => hik (congrArg e h)))
      (odd.injective.ne (fun h => hjk (congrArg e h))) s s'
  refine ⟨K, hKJ, hK, T, hsym, hmember, ?_, havoid⟩
  intro i hi j hj k hk hij hjk
  have hrelK : A.orderedOneSidedBad μ Φ Ψ γ r i j k (T 2 i j) (T 1 i k) (T 0 j k) := by
    obtain ⟨a, _, rfl⟩ := mem_map.mp hi
    obtain ⟨b, _, rfl⟩ := mem_map.mp hj
    obtain ⟨c, _, rfl⟩ := mem_map.mp hk
    have hab : a < b := e.lt_iff_lt.mp hij
    have hbc : b < c := e.lt_iff_lt.mp hjk
    change A.orderedOneSidedBad μ Φ Ψ γ r
      (g (f (odd a))) (g (f (odd b))) (g (f (odd c)))
      (T 2 (g (f (odd a))) (g (f (odd b))))
      (T 1 (g (f (odd a))) (g (f (odd c))))
      (T 0 (g (f (odd b))) (g (f (odd c))))
    rw [heval, heval, heval]
    exact (hrel (odd a) (odd b) (odd c) (odd.strictMono hab) (odd.strictMono hbc)).2
  fin_cases r <;> simp only [growthCompletionMass, orderedOneSidedBad,
    Matrix.cons_val_zero', Matrix.cons_val_succ'] at hrelK ⊢
  · exact A.completion_outside_union_of_bad_nonexceptional hμ Φ Ψ i j k _ _ hrelK
      (havoid i hi j hj k hk hij.ne (hij.trans hjk).ne hjk.ne 2 1)
  · apply A.completion_outside_union_of_bad_nonexceptional hμ Φ Ψ j i k _ _ hrelK
    have h := havoid j hj i hi k hk hij.ne' hjk.ne (hij.trans hjk).ne 2 0
    rw [hsym 2 j i] at h
    exact h
  · apply A.completion_outside_union_of_bad_nonexceptional hμ Φ Ψ k i j _ _ hrelK
    have h := havoid k hk i hi j hj (hij.trans hjk).ne' hjk.ne' hij.ne 1 0
    rw [hsym 1 k i, hsym 0 k j] at h
    exact h

theorem inside_avoiding_links_intersect (A : PairSystem I X) {μ : X → ℝ}
    (hμ : IsProbabilityWeight μ) {J : Finset I} (Φ : PairSet I X) {γ ε : ℝ}
    (hγ : 0 < γ) (hγε : γ ≤ ε) (hdense : A.CompletionDense μ (1 / 3 + ε))
    (hwidth : HasWidth μ J Φ (1 / 3 + ε)) (T : Fin 3 → I → I → X)
    (hsym : ∀ s i j, T s i j = T s j i)
    (hmem : ∀ s i, i ∈ J → ∀ j ∈ J, i ≠ j → T s i j ∈ Φ i j)
    (havoid : ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i ≠ j → i ≠ k → j ≠ k → ∀ s s',
      ¬ A.Exceptional μ Φ (γ / 2) i j k (T s i j) (T s' i k))
    (s s' : Fin 3) {i j k l : I} (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (hl : l ∈ J)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ε ≤ mass μ (A.link (T s) k i j ∩ A.link (T s') l i j) := by
  have hQ : 1 / 3 + ε ≤ mass μ (A.link (T s) k i j) := by
    simpa only [event_eq_mass, link] using
      hdense k i j hik.symm hjk.symm hij (T s i k) (T s j k)
  have hR : 1 / 3 + ε ≤ mass μ (A.link (T s') l i j) := by
    simpa only [event_eq_mass, link] using
      hdense l i j hil.symm hjl.symm hij (T s' i l) (T s' j l)
  have hQsmall : mass μ (A.link (T s) k i j ∩ Φ i j) < γ / 2 := by
    apply A.link_hole_mass_lt_of_nonexceptional μ (T s) Φ k i j
      (hmem s i hi k hk hik) (hmem s j hj k hk hjk)
    have h := havoid k hk i hi j hj hik.symm hjk.symm hij s s
    rw [hsym s k i, hsym s k j] at h
    exact h
  have hRsmall : mass μ (A.link (T s') l i j ∩ Φ i j) < γ / 2 := by
    apply A.link_hole_mass_lt_of_nonexceptional μ (T s') Φ l i j
      (hmem s' i hi l hl hil) (hmem s' j hj l hl hjl)
    have h := havoid l hl i hi j hj hil.symm hjl.symm hij s' s'
    rw [hsym s' l i, hsym s' l j] at h
    exact h
  exact (two_avoiding_wide_set_intersect hμ (A.link (T s) k i j)
    (A.link (T s') l i j) (Φ i j) hQ hR (hwidth i hi j hj hij)
    (by linarith) (by linarith)).le

theorem growthCompletionMass_symm (A : PairSystem I X) (μ : X → ℝ)
    (Φ Ψ : PairSet I X) (T : Fin 3 → I → I → X) (r : Fin 3) (i j k : I) :
    A.growthCompletionMass μ Φ Ψ T r i j k = A.growthCompletionMass μ Ψ Φ T r i j k := by
  simp only [growthCompletionMass, Finset.union_comm]

theorem FewBadCherries.of_ordered [LinearOrder I] {A : PairSystem I X} {μ : X → ℝ}
    {J : Finset I} {Φ Ψ : PairSet I X} {γ error : ℝ}
    (h : ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i < j → j < k →
      (mean μ (fun a => event μ (A.BadCherry μ Φ Ψ γ i j k a)) ≤ error) ∧
      (mean μ (fun a => event μ (A.BadCherry μ Φ Ψ γ j i k a)) ≤ error) ∧
      (mean μ (fun a => event μ (A.BadCherry μ Φ Ψ γ k i j a)) ≤ error)) :
    A.FewBadCherries μ J Φ Ψ γ error := by
  intro i hi j hj k hk hij hik hjk
  rcases lt_or_gt_of_ne hij with hij | hji
  · rcases lt_or_gt_of_ne hjk with hjk | hkj
    · exact (h i hi j hj k hk hij hjk).1
    · rcases lt_or_gt_of_ne hik with hik | hki
      · rw [A.badCherry_mass_swap_last μ Φ Ψ γ i j k]
        exact (h i hi k hk j hj hik hkj).1
      · rw [A.badCherry_mass_swap_last μ Φ Ψ γ i j k]
        exact (h k hk i hi j hj hki hij).2.1
  · rcases lt_or_gt_of_ne hik with hik | hki
    · exact (h j hj i hi k hk hji hik).2.1
    · rcases lt_or_gt_of_ne hjk with hjk | hkj
      · exact (h j hj k hk i hi hjk hki).2.2
      · rw [A.badCherry_mass_swap_last μ Φ Ψ γ i j k]
        exact (h k hk j hj i hi hkj hji).2.2

/-- One Ramsey step either makes every bad-cherry orientation rare, or
fixes an orientation and one of the two holes with positive bad mass. -/
theorem exists_bad_cherry_homogeneous (t : ℕ) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ (J : Finset I) (Φ Ψ : PairSet I X) (γ error : ℝ), N ≤ J.card →
      ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧
        (A.FewBadCherries μ K Φ Ψ γ error ∨ ∃ r : Fin 3, ∃ b : Bool,
          ∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, i < j → j < k →
            error / 2 < A.orderedOneSidedBadMass μ
              (chooseHole Φ Ψ b) (chooseHole Ψ Φ b) γ r i j k) := by
  classical
  obtain ⟨N, hN⟩ := Ramsey.exists_mono_ordered_tuples 3 t (Option (Fin 3 × Bool))
  refine ⟨N, ?_⟩
  intro I instI X instX A μ hμ J Φ Ψ γ error hJ
  let P : (Fin 3 ↪o I) → (Fin 3 × Bool) → Prop := fun f c =>
    error / 2 < A.orderedOneSidedBadMass μ (chooseHole Φ Ψ c.2)
      (chooseHole Ψ Φ c.2) γ c.1 (f 0) (f 1) (f 2)
  let C : (Fin 3 ↪o I) → Option (Fin 3 × Bool) := fun f =>
    if h : ∃ c, P f c then some (Classical.choose h) else none
  have hnone (f : Fin 3 ↪o I) (hc : C f = none) : ¬ ∃ c, P f c := by
    intro hex
    simp only [C, dite_eq_left hex, Option.some_ne_none] at hc
  have hsome (f : Fin 3 ↪o I) (c : Fin 3 × Bool) (hc : C f = some c) : P f c := by
    dsimp only [C] at hc
    split at hc
    · rename_i hex
      have he : Classical.choose hex = c := Option.some.inj hc
      exact he ▸ Classical.choose_spec hex
    · cases hc
  obtain ⟨K, hKJ, hK, c, hc⟩ := hN I J hJ C
  have htriple {i j k : I} (hi : i ∈ K) (hj : j ∈ K) (hk : k ∈ K)
      (hij : i < j) (hjk : j < k) : C (K5Sampling.tripleEmbedding i j k hij hjk) = c := by
    apply hc
    intro a
    change ![i, j, k] a ∈ K
    fin_cases a <;> assumption
  refine ⟨K, hKJ, hK, ?_⟩
  cases c with
  | none =>
      left
      apply FewBadCherries.of_ordered
      intro i hi j hj k hk hij hjk
      let f := K5Sampling.tripleEmbedding i j k hij hjk
      have h0 : f 0 = i := rfl
      have h1 : f 1 = j := rfl
      have h2 : f 2 = k := rfl
      have hn (r : Fin 3) (b : Bool) :
          A.orderedOneSidedBadMass μ (chooseHole Φ Ψ b) (chooseHole Ψ Φ b) γ r i j k ≤ error / 2 := by
        apply le_of_not_gt
        intro hp
        apply hnone f (htriple hi hj hk hij hjk)
        refine ⟨(r, b), ?_⟩
        dsimp only [P]
        rw [h0, h1, h2]
        exact hp
      have hleft := A.badCherry_mass_le_oneSided_sum hμ.1 Φ Ψ γ i j k
      have hmiddle := A.badCherry_mass_le_oneSided_sum hμ.1 Φ Ψ γ j i k
      have hright := A.badCherry_mass_le_oneSided_sum hμ.1 Φ Ψ γ k i j
      have h00 := hn 0 false
      have h01 := hn 0 true
      have h10 := hn 1 false
      have h11 := hn 1 true
      have h20 := hn 2 false
      have h21 := hn 2 true
      change A.oneSidedBadMass μ Ψ Φ γ i j k ≤ error / 2 at h00
      change A.oneSidedBadMass μ Φ Ψ γ i j k ≤ error / 2 at h01
      change A.oneSidedBadMass μ Ψ Φ γ j i k ≤ error / 2 at h10
      change A.oneSidedBadMass μ Φ Ψ γ j i k ≤ error / 2 at h11
      change A.oneSidedBadMass μ Ψ Φ γ k i j ≤ error / 2 at h20
      change A.oneSidedBadMass μ Φ Ψ γ k i j ≤ error / 2 at h21
      exact ⟨by linarith, by linarith, by linarith⟩
  | some c =>
      right
      refine ⟨c.1, c.2, ?_⟩
      intro i hi j hj k hk hij hjk
      have h := hsome (K5Sampling.tripleEmbedding i j k hij hjk) c (htriple hi hj hk hij hjk)
      exact h

end SingletonTransfer.Cherry.PairSystem
