module

public import SingletonTransfer.Cherry.K5ThreeSetMass
public import SingletonTransfer.Cherry.K5TripleSections
public import SingletonTransfer.Cherry.K5IntersectingLinks
public import SingletonTransfer.Cherry.K5PairReindex
public import SingletonTransfer.Cherry.K5OrderedCoordinates
public import SingletonTransfer.Ramsey.FiniteSubset
public import SingletonTransfer.Cherry.K5PairTransversals
public import SingletonTransfer.Cherry.K5HoleHomogeneity

/-!
# Transitivity of wide holes

This proves Lemma 4.10 of Berger--Piga--Reiher--Rödl--Schacht for the actual
finite probability law and actual edges of a pair system. On a bad set,
the intersection/union restriction has mass at least `2 * ε^3`. Triple
Ramsey fixes one middle hole with mass at least `ε^3`; simultaneous sampling
avoids the union of the three exceptional-cherry events. Three ordered
blocks then give two pairs of intersecting links and a five-clique.

The final theorem chooses the hole accuracy before the requested number
of indices, uniformly over finite alphabets and probability weights.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset K5Averaging Palette WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {X : Type v} [Fintype X]

theorem transitivity_restriction_mass_lower (A : PairSystem I X)
    {μ : X → ℝ} (hμ : IsProbabilityWeight μ) {K : Finset I}
    (Φ Ψ Ω : PairSet I X) {ε : ℝ} (hε : 0 < ε)
    (hdense : A.CompletionDense μ (1 / 3 + ε))
    (hΦ : HasWidth μ K Φ (1 / 3 + ε))
    (hΩ : HasWidth μ K Ω (1 / 3 + ε))
    (hΦΨ : Intersects μ K Φ Ψ ε) (hΨΩ : Intersects μ K Ψ Ω ε)
    (hΦΩ : DisjointAt μ K Φ Ω ε)
    {i j k : I} (hi : i ∈ K) (hj : j ∈ K) (hk : k ∈ K)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    2 * ε ^ 3 ≤ A.tripleMass μ i j k
      (Φ i j ∩ Ψ i j) (Φ i k ∪ Ω i k) (Ψ j k ∩ Ω j k) := by
  have hsections (a c : X) :
      2 * ε ≤ event μ (fun b => b ∈ Φ i k ∪ Ω i k ∧ A.Edge i j k a b c) := by
    let N := univ.filter (fun b => A.Edge i j k a b c)
    have hN : 1 / 3 + ε ≤ mass μ N := by
      have h := hdense j i k (Ne.symm hij) hjk hik a c
      have he : event μ (fun b => A.Edge j i k a c b) = mass μ N := by
        rw [event_eq_mass]
        apply congrArg (mass μ)
        ext b
        simp only [N, mem_filter, mem_univ, true_and]
        exact (A.swap i j k a b c).symm
      exact h.trans_eq he
    have hwide := wide_neighbourhood_meets_union hμ N (Φ i k) (Ω i k)
      hN (hΦ i hi k hk hik) (hΩ i hi k hk hik) (hΦΩ i hi k hk hik)
    have he : mass μ (N ∩ (Φ i k ∪ Ω i k)) =
        event μ (fun b => b ∈ Φ i k ∪ Ω i k ∧ A.Edge i j k a b c) := by
      rw [event_eq_mass]
      apply congrArg (mass μ)
      ext b
      simp only [N, mem_inter, mem_filter, mem_univ, true_and, and_comm]
    exact hwide.le.trans_eq he
  have hleft := hΦΨ i hi j hj hij
  have hright := hΨΩ j hj k hk hjk
  calc
    2 * ε ^ 3 = (2 * ε) * ε * ε := by ring
    _ ≤ (2 * ε) * mass μ (Φ i j ∩ Ψ i j) * mass μ (Ψ j k ∩ Ω j k) := by
      gcongr
      exact mul_nonneg (by positivity) (mass_nonneg hμ.1 _)
    _ ≤ _ := A.tripleMass_lower_of_middle_sections hμ.1 i j k _ _ _
      (fun a _ c _ => hsections a c)

theorem link_hole_mass (A : PairSystem I X) (μ : X → ℝ)
    (Q : I → I → X) (Φ : PairSet I X) (l i j : I) :
    mass μ (A.link Q l i j ∩ Φ i j) =
      event μ (fun c => c ∈ Φ i j ∧ A.Edge l i j (Q i l) (Q j l) c) := by
  rw [event_eq_mass]
  apply congrArg (mass μ)
  ext c
  simp only [link, mem_inter, mem_filter, mem_univ, true_and, and_comm]

theorem link_hole_mass_lt_of_nonexceptional (A : PairSystem I X) (μ : X → ℝ)
    (Q : I → I → X) (Φ : PairSet I X) (l i j : I) {ε : ℝ}
    (hi : Q i l ∈ Φ i l) (hj : Q j l ∈ Φ j l)
    (havoid : ¬ A.Exceptional μ Φ ε l i j (Q i l) (Q j l)) :
    mass μ (A.link Q l i j ∩ Φ i j) < ε := by
  apply lt_of_not_ge
  intro h
  apply havoid
  refine ⟨?_, ?_, h.trans_eq (A.link_hole_mass μ Q Φ l i j)⟩
  · simpa only [Φ.symmetric l i] using hi
  · simpa only [Φ.symmetric l j] using hj

theorem intersecting_links_of_nonexceptional (A : PairSystem I X)
    {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    (K L M : Finset I) (Q R : I → I → X) (Φ : PairSet I X) {ε : ℝ}
    (hdense : A.CompletionDense μ (1 / 3 + ε))
    (hwidth : HasWidth μ K Φ (1 / 3 + ε))
    (hKL : Disjoint K L) (hKM : Disjoint K M)
    (hQ : ∀ i ∈ K, ∀ l ∈ L, Q i l ∈ Φ i l)
    (hR : ∀ i ∈ K, ∀ m ∈ M, R i m ∈ Φ i m)
    (hQavoid : ∀ l ∈ L, ∀ i ∈ K, ∀ j ∈ K, i ≠ j →
      ¬ A.Exceptional μ Φ ε l i j (Q i l) (Q j l))
    (hRavoid : ∀ m ∈ M, ∀ i ∈ K, ∀ j ∈ K, i ≠ j →
      ¬ A.Exceptional μ Φ ε m i j (R i m) (R j m)) :
    A.IntersectingLinks μ K L M Q R ε := by
  intro l hl m hm i hi j hj hij
  have hlK : l ∉ K := fun h => Finset.disjoint_left.mp hKL h hl
  have hmK : m ∉ K := fun h => Finset.disjoint_left.mp hKM h hm
  have hQwidth := hdense.link_width Q K l hlK i hi j hj hij
  have hRwidth := hdense.link_width R K m hmK i hi j hj hij
  have hQsmall := A.link_hole_mass_lt_of_nonexceptional μ Q Φ l i j
    (hQ i hi l hl) (hQ j hj l hl) (hQavoid l hl i hi j hj hij)
  have hRsmall := A.link_hole_mass_lt_of_nonexceptional μ R Φ m i j
    (hR i hi m hm) (hR j hj m hm) (hRavoid m hm i hi j hj hij)
  exact (two_avoiding_wide_set_intersect hμ (A.link Q l i j) (A.link R m i j)
    (Φ i j) hQwidth hRwidth (hwidth i hi j hj hij) hQsmall hRsmall).le

/-- A single index threshold suffices for the two-intersecting-links
argument, independently of the size of the finite probability space. -/
theorem exists_order_two_intersecting_links {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ (I : Type u) (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ),
      IsProbabilityWeight μ → ∀ (K L M : Finset I) (Q R S : I → I → X),
      N ≤ K.card → N ≤ L.card → N ≤ M.card →
      Disjoint K L → Disjoint K M → Disjoint L M →
      A.Inhabited K L M Q R S →
      A.IntersectingLinks μ K L M Q R δ →
      A.IntersectingLinks μ L K M (fun i j => Q j i) S δ →
      Nonempty A.FiveWitness := by
  classical
  obtain ⟨p, hp⟩ := exists_nat_gt (1 / δ)
  have hpδ : 1 < δ * (p : ℝ) := by
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hp
  have hpow : 0 < δ ^ (p ^ 2) := pow_pos hδ _
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ ^ (p ^ 2))
  let N := max p (max n 1)
  refine ⟨N, by omega, ?_⟩
  intro I X inst A μ hμ K L M Q R S hK hL hM hKL hKM hLM hinh hQR hQS
  obtain ⟨K', hK'K, hK'card⟩ :=
    Finset.exists_subset_card_eq (show p ≤ K.card by exact (Nat.le_max_left _ _).trans hK)
  have hLsize : 2 ≤ δ ^ (K'.card ^ 2) * (L.card : ℝ) := by
    rw [hK'card]
    have hnL : n ≤ L.card := (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hL)
    have h := (div_lt_iff₀ hpow).mp (hn.trans_le (Nat.cast_le.mpr hnL))
    simpa only [mul_comm] using h.le
  have hMpos : M.Nonempty := Finset.card_pos.mp (by omega)
  apply A.exists_five_of_two_intersecting_links μ hμ K' L M Q R S hδ.le hδone
    (hKL.mono_left hK'K) (hKM.mono_left hK'K) hLM hMpos
    (by simpa only [hK'card] using hpδ) hLsize
    (hinh.restrict hK'K (Finset.Subset.refl _) (Finset.Subset.refl _))
  · intro l hl m hm
    exact (hQR l hl m hm).restrict hK'K
  · intro k hk m hm
    exact hQS k (hK'K hk) m hm

/-- The contradiction at the end of the transitivity proof: the shared
transversal lies in two wide holes, and the other two transversals lie in
the corresponding holes, with every relevant cherry nonexceptional. -/
theorem exists_order_nonexceptional_transversals {ε : ℝ}
    (hε : 0 < ε) (hεone : ε ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ (I : Type u) (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ),
      IsProbabilityWeight μ → ∀ (K L M : Finset I) (Q R S : I → I → X)
        (Φ Ψ : PairSet I X),
      N ≤ K.card → N ≤ L.card → N ≤ M.card →
      Disjoint K L → Disjoint K M → Disjoint L M →
      A.CompletionDense μ (1 / 3 + ε) →
      HasWidth μ K Φ (1 / 3 + ε) → HasWidth μ L Ψ (1 / 3 + ε) →
      A.Inhabited K L M Q R S →
      (∀ k ∈ K, ∀ l ∈ L, Q k l ∈ Φ k l ∧ Q k l ∈ Ψ k l) →
      (∀ k ∈ K, ∀ m ∈ M, R k m ∈ Φ k m) →
      (∀ l ∈ L, ∀ m ∈ M, S l m ∈ Ψ l m) →
      (∀ l ∈ L, ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' →
        ¬ A.Exceptional μ Φ ε l k k' (Q k l) (Q k' l)) →
      (∀ m ∈ M, ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' →
        ¬ A.Exceptional μ Φ ε m k k' (R k m) (R k' m)) →
      (∀ k ∈ K, ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' →
        ¬ A.Exceptional μ Ψ ε k l l' (Q k l) (Q k l')) →
      (∀ m ∈ M, ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' →
        ¬ A.Exceptional μ Ψ ε m l l' (S l m) (S l' m)) →
      Nonempty A.FiveWitness := by
  obtain ⟨N, hN, hforce⟩ := exists_order_two_intersecting_links.{u,v} hε hεone
  refine ⟨N, hN, ?_⟩
  intro I X inst A μ hμ K L M Q R S Φ Ψ hK hL hM hKL hKM hLM hdense hΦ hΨ
    hinh hQ hR hS hQΦ hRΦ hQΨ hSΨ
  apply hforce I X A μ hμ K L M Q R S hK hL hM hKL hKM hLM hinh
  · exact A.intersecting_links_of_nonexceptional hμ K L M Q R Φ hdense hΦ hKL hKM
      (fun k hk l hl => (hQ k hk l hl).1) hR hQΦ hRΦ
  · apply A.intersecting_links_of_nonexceptional hμ L K M (fun i j => Q j i) S Ψ
      hdense hΨ hKL.symm hLM
    · intro l hl k hk
      simpa only [Ψ.symmetric l k] using (hQ k hk l hl).2
    · exact hS
    · exact hQΨ
    · exact hSΨ

private theorem event_or_le {Y : Type*} [Fintype Y] {ν : Y → ℝ}
    (hν : ∀ y, 0 ≤ ν y) (P Q : Y → Prop) :
    event ν (fun y => P y ∨ Q y) ≤ event ν P + event ν Q := by
  unfold event
  rw [← mean_add]
  apply mean_mono hν
  intro y
  by_cases hp : P y <;> by_cases hq : Q y <;> simp [hp, hq]

theorem tripleMass_middle_union_le (A : PairSystem I X) {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (i j k : I) (U V V' W : Finset X) :
    A.tripleMass μ i j k U (V ∪ V') W ≤
      A.tripleMass μ i j k U V W + A.tripleMass μ i j k U V' W := by
  have hp (x : X × X × X) :
      (x.1 ∈ U ∧ x.2.1 ∈ V ∪ V' ∧ x.2.2 ∈ W ∧ A.Edge i j k x.1 x.2.1 x.2.2) ↔
      (x.1 ∈ U ∧ x.2.1 ∈ V ∧ x.2.2 ∈ W ∧ A.Edge i j k x.1 x.2.1 x.2.2) ∨
      (x.1 ∈ U ∧ x.2.1 ∈ V' ∧ x.2.2 ∈ W ∧ A.Edge i j k x.1 x.2.1 x.2.2) := by
    simp only [mem_union]
    tauto
  unfold tripleMass
  rw [event_congr _ hp]
  exact event_or_le (fun x : X × X × X => mul_nonneg (hμ x.1)
    (mul_nonneg (hμ x.2.1) (hμ x.2.2))) _ _

theorem transitivity_restriction_mass_dichotomy (A : PairSystem I X)
    {μ : X → ℝ} (hμ : IsProbabilityWeight μ) {K : Finset I}
    (Φ Ψ Ω : PairSet I X) {ε : ℝ} (hε : 0 < ε)
    (hdense : A.CompletionDense μ (1 / 3 + ε))
    (hΦ : HasWidth μ K Φ (1 / 3 + ε))
    (hΩ : HasWidth μ K Ω (1 / 3 + ε))
    (hΦΨ : Intersects μ K Φ Ψ ε) (hΨΩ : Intersects μ K Ψ Ω ε)
    (hΦΩ : DisjointAt μ K Φ Ω ε)
    {i j k : I} (hi : i ∈ K) (hj : j ∈ K) (hk : k ∈ K)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ε ^ 3 ≤ A.tripleMass μ i j k (Φ i j ∩ Ψ i j) (Φ i k) (Ψ j k ∩ Ω j k) ∨
    ε ^ 3 ≤ A.tripleMass μ i j k (Φ i j ∩ Ψ i j) (Ω i k) (Ψ j k ∩ Ω j k) := by
  have hlow := A.transitivity_restriction_mass_lower hμ Φ Ψ Ω hε hdense hΦ hΩ
    hΦΨ hΨΩ hΦΩ hi hj hk hij hik hjk
  have hup := A.tripleMass_middle_union_le hμ.1 i j k
    (Φ i j ∩ Ψ i j) (Φ i k) (Ω i k) (Ψ j k ∩ Ω j k)
  by_cases h : ε ^ 3 ≤ A.tripleMass μ i j k
      (Φ i j ∩ Ψ i j) (Φ i k) (Ψ j k ∩ Ω j k)
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Triple Ramsey makes the same choice of middle hole work for every
ordered triple, without losing more than a factor two of the density. -/
theorem exists_uniform_middle_restriction (m : ℕ) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ (J : Finset I) (Φ Ψ Ω : PairSet I X) (ε : ℝ),
      N ≤ J.card → 0 < ε → A.CompletionDense μ (1 / 3 + ε) →
      HasWidth μ J Φ (1 / 3 + ε) → HasWidth μ J Ω (1 / 3 + ε) →
      Intersects μ J Φ Ψ ε → Intersects μ J Ψ Ω ε → DisjointAt μ J Φ Ω ε →
      ∃ K : Finset I, K ⊆ J ∧ K.card = m ∧
        ∃ Θ : PairSet I X, (Θ = Φ ∨ Θ = Ω) ∧
          ∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, i < j → j < k →
            ε ^ 3 ≤ A.tripleMass μ i j k (Φ i j ∩ Ψ i j) (Θ i k) (Ψ j k ∩ Ω j k) := by
  classical
  obtain ⟨N, hN⟩ := Ramsey.exists_mono_subset 3 m Bool
  refine ⟨N, ?_⟩
  intro I instI X instX A μ hμ J Φ Ψ Ω ε hJ hε hdense hΦ hΩ hΦΨ hΨΩ hΦΩ
  let C : Face 3 I → Bool := fun e =>
    let f := e.val.orderEmbOfFin e.property
    decide (ε ^ 3 ≤ A.tripleMass μ (f 0) (f 1) (f 2)
      (Φ (f 0) (f 1) ∩ Ψ (f 0) (f 1)) (Φ (f 0) (f 2))
      (Ψ (f 1) (f 2) ∩ Ω (f 1) (f 2)))
  obtain ⟨K, hKJ, hK, c, hc⟩ := hN I J hJ C
  have hcolour {i j k : I} (hi : i ∈ K) (hj : j ∈ K) (hk : k ∈ K)
      (hij : i < j) (hjk : j < k) :
      decide (ε ^ 3 ≤ A.tripleMass μ i j k
        (Φ i j ∩ Ψ i j) (Φ i k) (Ψ j k ∩ Ω j k)) = c := by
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
  cases c with
  | false =>
      refine ⟨K, hKJ, hK, Ω, Or.inr rfl, ?_⟩
      intro i hi j hj k hk hij hjk
      have hc' : ¬ ε ^ 3 ≤ A.tripleMass μ i j k
          (Φ i j ∩ Ψ i j) (Φ i k) (Ψ j k ∩ Ω j k) := by
        simpa only [decide_eq_false_iff_not] using hcolour hi hj hk hij hjk
      exact (A.transitivity_restriction_mass_dichotomy hμ Φ Ψ Ω hε hdense hΦ hΩ
        hΦΨ hΨΩ hΦΩ (hKJ hi) (hKJ hj) (hKJ hk)
        hij.ne (hij.trans hjk).ne hjk.ne).resolve_left hc'
  | true =>
      refine ⟨K, hKJ, hK, Φ, Or.inl rfl, ?_⟩
      intro i hi j hj k hk hij hjk
      simpa only [decide_eq_true_eq] using hcolour hi hj hk hij hjk

theorem three_holes_exceptional_union_le (A : PairSystem I X)
    {μ : X → ℝ} (hμ : IsProbabilityWeight μ) {J : Finset I}
    {Φ Ψ Ω : PairSet I X} {error width ε : ℝ} (hε : 0 < ε)
    (hΦ : A.Hole μ J Φ error width) (hΨ : A.Hole μ J Ψ error width)
    (hΩ : A.Hole μ J Ω error width)
    {i j k : I} (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    mean μ (fun a => event μ (fun b => A.Exceptional μ Φ ε i j k a b ∨
      A.Exceptional μ Ψ ε i j k a b ∨ A.Exceptional μ Ω ε i j k a b)) ≤ 3 * error / ε := by
  rw [← event_pair]
  have hp : ∀ x : X × X, 0 ≤ prodWeight μ μ x :=
    fun x => mul_nonneg (hμ.1 x.1) (hμ.1 x.2)
  have hu := event_or_le hp
    (fun x => A.Exceptional μ Φ ε i j k x.1 x.2)
    (fun x => A.Exceptional μ Ψ ε i j k x.1 x.2 ∨
      A.Exceptional μ Ω ε i j k x.1 x.2)
  have hv := event_or_le hp
    (fun x => A.Exceptional μ Ψ ε i j k x.1 x.2)
    (fun x => A.Exceptional μ Ω ε i j k x.1 x.2)
  have h1 := hΦ.exceptional_event_le hμ hε hi hj hk hij hik hjk
  have h2 := hΨ.exceptional_event_le hμ hε hi hj hk hij hik hjk
  have h3 := hΩ.exceptional_event_le hμ hε hi hj hk hij hik hjk
  rw [mul_div_assoc]
  linarith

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

/-- The three ordered blocks extracted after sampling force a five-clique
for either of the two possible middle holes. The threshold is uniform in
the alphabet and probability law. -/
theorem exists_order_three_hole_transversals {ε : ℝ}
    (hε : 0 < ε) (hεone : ε ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ (X : Type v) [Fintype X]
      (A : PairSystem (Fin (3 * N)) X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ (Φ Ψ Ω Θ : PairSet (Fin (3 * N)) X),
      A.CompletionDense μ (1 / 3 + ε) →
      HasWidth μ univ Φ (1 / 3 + ε) → HasWidth μ univ Ψ (1 / 3 + ε) →
      HasWidth μ univ Ω (1 / 3 + ε) → (Θ = Φ ∨ Θ = Ω) →
      ∀ T : Fin 3 → Fin (3 * N) → Fin (3 * N) → X,
      (∀ s i j, T s i j = T s j i) →
      (∀ i j k, i < j → j < k →
        T 2 i j ∈ Φ i j ∩ Ψ i j ∧ T 1 i k ∈ Θ i k ∧
        T 0 j k ∈ Ψ j k ∩ Ω j k ∧ A.Edge i j k (T 2 i j) (T 1 i k) (T 0 j k)) →
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ s s',
        ¬ (A.Exceptional μ Φ ε i j k (T s i j) (T s' i k) ∨
          A.Exceptional μ Ψ ε i j k (T s i j) (T s' i k) ∨
          A.Exceptional μ Ω ε i j k (T s i j) (T s' i k))) →
      Nonempty A.FiveWitness := by
  obtain ⟨N, hN, hforce⟩ := exists_order_nonexceptional_transversals.{0,v} hε hεone
  refine ⟨N, hN, ?_⟩
  intro X inst A μ hμ Φ Ψ Ω Θ hdense hΦ hΨ hΩ hΘ T hsym htrip havoid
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
  have hQ : ∀ k ∈ K, ∀ l ∈ L, T 2 k l ∈ Φ k l ∧ T 2 k l ∈ Ψ k l := by
    intro k hk l hl
    exact mem_inter.mp (htrip k l m₀ (hKLord k hk l hl) (hLMord l hl m₀ hm₀)).1
  have hR : ∀ k ∈ K, ∀ m ∈ M, T 1 k m ∈ Θ k m := by
    intro k hk m hm
    exact (htrip k l₀ m (hKLord k hk l₀ hl₀) (hLMord l₀ hl₀ m hm)).2.1
  have hS : ∀ l ∈ L, ∀ m ∈ M, T 0 l m ∈ Ψ l m ∧ T 0 l m ∈ Ω l m := by
    intro l hl m hm
    exact mem_inter.mp (htrip k₀ l m (hKLord k₀ hk₀ l hl) (hLMord l hl m hm)).2.2.1
  have ha (Ξ : PairSet (Fin (3 * N)) X) (hΞ : Ξ = Φ ∨ Ξ = Ψ ∨ Ξ = Ω)
      (s : Fin 3) (i j k : Fin (3 * N)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ¬ A.Exceptional μ Ξ ε i j k (T s i j) (T s i k) := by
    intro he
    apply havoid i j k hij hik hjk s s
    rcases hΞ with rfl | rfl | rfl
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  have har (Ξ : PairSet (Fin (3 * N)) X) (hΞ : Ξ = Φ ∨ Ξ = Ψ ∨ Ξ = Ω)
      (s : Fin 3) (i j k : Fin (3 * N)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ¬ A.Exceptional μ Ξ ε i j k (T s j i) (T s k i) := by
    rw [hsym s j i, hsym s k i]
    exact ha Ξ hΞ s i j k hij hik hjk
  rcases hΘ with hΘ | hΘ
  · subst Θ
    apply hforce (Fin (3 * N)) X A μ hμ K L M (T 2) (T 1) (T 0) Φ Ψ
      (by omega) (by omega) (by omega) hKL hKM hLM hdense
      (hΦ.restrict (subset_univ _)) (hΨ.restrict (subset_univ _)) hinh hQ hR
      (fun l hl m hm => (hS l hl m hm).1)
    · intro l hl k hk k' hk' hkk'
      exact har Φ (Or.inl rfl) 2 l k k'
        (hKLord k hk l hl).ne' (hKLord k' hk' l hl).ne' hkk'
    · intro m hm k hk k' hk' hkk'
      exact har Φ (Or.inl rfl) 1 m k k'
        (hKMord k hk m hm).ne' (hKMord k' hk' m hm).ne' hkk'
    · intro k hk l hl l' hl' hll'
      exact ha Ψ (Or.inr (Or.inl rfl)) 2 k l l'
        (hKLord k hk l hl).ne (hKLord k hk l' hl').ne hll'
    · intro m hm l hl l' hl' hll'
      exact har Ψ (Or.inr (Or.inl rfl)) 0 m l l'
        (hLMord l hl m hm).ne' (hLMord l' hl' m hm).ne' hll'
  · subst Θ
    apply hforce (Fin (3 * N)) X A μ hμ L M K (T 0)
      (fun l k => T 2 k l) (fun m k => T 1 k m) Ψ Ω
      (by omega) (by omega) (by omega) hLM hKL.symm hKM.symm hdense
      (hΨ.restrict (subset_univ _)) (hΩ.restrict (subset_univ _))
    · intro l hl m hm k hk
      exact (A.cycle k l m (T 2 k l) (T 1 k m) (T 0 l m)).mp (hinh k hk l hl m hm)
    · exact hS
    · intro l hl k hk
      simpa only [Ψ.symmetric l k] using (hQ k hk l hl).2
    · intro m hm k hk
      simpa only [Ω.symmetric m k] using hR k hk m hm
    · intro m hm l hl l' hl' hll'
      exact har Ψ (Or.inr (Or.inl rfl)) 0 m l l'
        (hLMord l hl m hm).ne' (hLMord l' hl' m hm).ne' hll'
    · intro k hk l hl l' hl' hll'
      exact ha Ψ (Or.inr (Or.inl rfl)) 2 k l l'
        (hKLord k hk l hl).ne (hKLord k hk l' hl').ne hll'
    · intro l hl m hm m' hm' hmm'
      exact ha Ω (Or.inr (Or.inr rfl)) 0 l m m'
        (hLMord l hl m hm).ne (hLMord l hl m' hm').ne hmm'
    · intro k hk m hm m' hm' hmm'
      exact ha Ω (Or.inr (Or.inr rfl)) 1 k m m'
        (hKMord k hk m hm).ne (hKMord k hk m' hm').ne hmm'

private def pullbackPairSet {J : Type*} (Φ : PairSet I X) (f : J → I) : PairSet J X where
  sets i j := Φ (f i) (f j)
  symmetric i j := Φ.symmetric (f i) (f j)

/-- A fixed sufficiently large set on which the first and third holes
are disjoint already forces a five-clique. Both the hole error and the
index threshold depend only on `ε`, not on the alphabet or its weights. -/
theorem exists_hole_transitivity_obstruction {ε : ℝ}
    (hε : 0 < ε) (hεone : ε ≤ 1) :
    ∃ error : ℝ, 0 < error ∧ ∃ n : ℕ,
      ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
        (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
        ∀ (J : Finset I) (Φ Ψ Ω : PairSet I X), n ≤ J.card →
        A.CompletionDense μ (1 / 3 + ε) →
        A.Hole μ J Φ error (1 / 3 + ε) → A.Hole μ J Ψ error (1 / 3 + ε) →
        A.Hole μ J Ω error (1 / 3 + ε) →
        Intersects μ J Φ Ψ ε → Intersects μ J Ψ Ω ε → DisjointAt μ J Φ Ω ε →
        Nonempty A.FiveWitness := by
  obtain ⟨N, hN, hforce⟩ := exists_order_three_hole_transversals.{v} hε hεone
  obtain ⟨m, τ, hτ, hsample⟩ := exists_avoiding_ordered_transversals.{v}
    (3 * N) (by omega) (pow_pos hε 3)
  obtain ⟨n, hramsey⟩ := exists_uniform_middle_restriction.{u,v} m
  refine ⟨τ * ε / 3, by positivity, n, ?_⟩
  intro I instI X instX A μ hμ J Φ Ψ Ω hJ hdense hΦ hΨ hΩ hΦΨ hΨΩ hΦΩ
  obtain ⟨K, hKJ, hK, Θ, hΘ, hmiddle⟩ :=
    hramsey I X A μ hμ J Φ Ψ Ω ε hJ hε hdense hΦ.1 hΩ.1 hΦΨ hΨΩ hΦΩ
  let g : Fin m ↪o I := K.orderEmbOfFin hK
  have hg (i : Fin m) : g i ∈ J := hKJ (K.orderEmbOfFin_mem hK i)
  let B : Fin m → Fin m → Fin m → X → X → X → Prop := fun i j k a b c =>
    a ∈ Φ (g i) (g j) ∩ Ψ (g i) (g j) ∧ b ∈ Θ (g i) (g k) ∧
    c ∈ Ψ (g j) (g k) ∩ Ω (g j) (g k) ∧ A.Edge (g i) (g j) (g k) a b c
  let bad : Fin m → Fin m → Fin m → X → X → Prop := fun i j k a b =>
    A.Exceptional μ Φ ε (g i) (g j) (g k) a b ∨
    A.Exceptional μ Ψ ε (g i) (g j) (g k) a b ∨
    A.Exceptional μ Ω ε (g i) (g j) (g k) a b
  have hden : ∀ i j k, i < j → j < k →
      ε ^ 3 ≤ mean μ (fun a => mean μ (fun b => event μ (B i j k a b))) := by
    intro i j k hij hjk
    have h := hmiddle (g i) (K.orderEmbOfFin_mem hK i)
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
    have h := A.three_holes_exceptional_union_le hμ hε hΦ hΨ hΩ
      (hg i) (hg j) (hg k) (g.injective.ne hij) (g.injective.ne hik) (g.injective.ne hjk)
    have he : 3 * (τ * ε / 3) / ε = τ := by field_simp [hε.ne']
    exact h.trans_eq he
  obtain ⟨f, T, hsym, hinh, havoid⟩ := hsample X μ hμ B bad hden hbad
  let e : Fin (3 * N) ↪ I := f.toEmbedding.trans g.toEmbedding
  have he (i : Fin (3 * N)) : e i ∈ J := hg (f i)
  have hclique : Nonempty (A.reindex e).FiveWitness := by
    apply hforce X (A.reindex e) μ hμ
      (pullbackPairSet Φ e) (pullbackPairSet Ψ e) (pullbackPairSet Ω e)
      (pullbackPairSet Θ e) (hdense.reindex e)
      ?_ ?_ ?_ ?_ (fun s i j => T s (f i) (f j))
      (fun s i j => hsym s (f i) (f j)) ?_ ?_
    · intro i _ j _ hij
      exact hΦ.1 (e i) (he i) (e j) (he j) (e.injective.ne hij)
    · intro i _ j _ hij
      exact hΨ.1 (e i) (he i) (e j) (he j) (e.injective.ne hij)
    · intro i _ j _ hij
      exact hΩ.1 (e i) (he i) (e j) (he j) (e.injective.ne hij)
    · rcases hΘ with h | h
      · exact Or.inl (congrArg (fun Ξ => pullbackPairSet Ξ e) h)
      · exact Or.inr (congrArg (fun Ξ => pullbackPairSet Ξ e) h)
    · intro i j k hij hjk
      exact hinh i j k hij hjk
    · intro i j k hij hik hjk s s'
      exact havoid (f i) (f j) (f k)
        (f.injective.ne hij) (f.injective.ne hik) (f.injective.ne hjk) s s'
  rcases hclique with ⟨w⟩
  exact ⟨w.mapIndex e⟩

/-- Lemma 4.10: intersection of sufficiently accurate wide holes is
transitive after passing to any prescribed finite number of indices.
The hole accuracy is chosen before the requested number of indices. -/
theorem exists_hole_transitivity {ε : ℝ} (hε : 0 < ε) :
    ∃ error : ℝ, 0 < error ∧ ∀ t : ℕ, ∃ N : ℕ,
      ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
        (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
        ∀ (J : Finset I) (Φ Ψ Ω : PairSet I X), N ≤ J.card →
        A.Wicked μ ε →
        A.Hole μ J Φ error (1 / 3 + ε) → A.Hole μ J Ψ error (1 / 3 + ε) →
        A.Hole μ J Ω error (1 / 3 + ε) →
        Intersects μ J Φ Ψ ε → Intersects μ J Ψ Ω ε →
        ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧ Intersects μ K Φ Ω ε := by
  by_cases hεone : ε ≤ 1
  · obtain ⟨error, herror, n, hn⟩ := exists_hole_transitivity_obstruction.{u,v} hε hεone
    refine ⟨error, herror, ?_⟩
    intro t
    obtain ⟨N, hN⟩ := exists_homogeneous_hole_pair.{u,v} (max t n)
    refine ⟨N, ?_⟩
    intro I instI X instX A μ hμ J Φ Ψ Ω hJ hwicked hΦ hΨ hΩ hΦΨ hΨΩ
    obtain ⟨K, hKJ, hK, hgood | hbad⟩ := hN I X μ ε Φ Ω J hJ
    · obtain ⟨L, hLK, hL⟩ := exists_subset_card_eq
        (show t ≤ K.card by rw [hK]; exact Nat.le_max_left _ _)
      exact ⟨L, hLK.trans hKJ, hL, hgood.restrict hLK⟩
    · exact (hwicked.2 (hn I X A μ hμ K Φ Ψ Ω
        (by rw [hK]; exact Nat.le_max_right _ _) hwicked.1
        (hΦ.restrict hKJ) (hΨ.restrict hKJ) (hΩ.restrict hKJ)
        (hΦΨ.restrict hKJ) (hΨΩ.restrict hKJ) hbad)).elim
  · refine ⟨1, by norm_num, fun t => ⟨max 2 t, ?_⟩⟩
    intro I instI X instX A μ hμ J Φ Ψ Ω hJ _ _ _ _ hΦΨ _
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < J.card by omega)
    have hlow := hΦΨ i hi j hj hij
    have hupp := mass_le_one hμ (Φ i j ∩ Ψ i j)
    exact (hεone (hlow.trans hupp)).elim

end SingletonTransfer.Cherry.PairSystem
