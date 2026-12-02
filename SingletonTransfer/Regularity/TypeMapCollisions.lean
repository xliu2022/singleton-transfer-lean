module

public import SingletonTransfer.Weighted.DenseBox
public import SingletonTransfer.Regularity.TypeMapPullback

/-!
# Removing collisions among repeated cluster types

Assigning several pattern vertices to the same cluster need not give a
globally injective vertex map. The birthday bound controls all such bad
assignments and leaves an actual injective assignment in every sufficiently
dense family, uniformly over the type map and all equal-size clusters.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open WeightedKernel

universe u v w

attribute [local instance] Classical.propDecidable

variable {J : Type u} [Fintype J] [DecidableEq J]

/-- The uniform product measure gives the normalized cardinality for any
finite position type, including the empty position type. -/
theorem mean_uniform_indicator_positions {n : ℕ} (A : Finset (J → Fin n)) :
    mean (piWeight (fun _ : J => uniformFinWeight n)) (indicator A) =
      (A.card : ℝ) / (n : ℝ) ^ Fintype.card J := by
  rw [mean_indicator]
  simp only [mass, piWeight, uniformFinWeight, Finset.prod_const, Finset.card_univ,
    Finset.sum_const, nsmul_eq_mul, div_pow, one_pow, mul_one_div]

/-- A sharp normalized birthday bound on the actual set of noninjective maps. -/
theorem card_noninjective_uniform_div_le {n : ℕ} (hn : 0 < n) :
    ((Finset.univ.filter (fun x : J → Fin n => ¬ Function.Injective x)).card : ℝ) /
        (n : ℝ) ^ Fintype.card J ≤ ((Fintype.card J).choose 2 : ℝ) / n := by
  have h := mean_noninjective_le_choose (A := J)
    (isProbabilityWeight_uniformFinWeight hn)
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    (fun _ => le_rfl)
  rw [← mean_uniform_indicator_positions]
  convert h using 1
  · congr 1
    funext x
    by_cases hx : Function.Injective x <;> simp [indicator, hx]
  · simp only [mul_one_div]

variable {I : Type v} {V : I → Type w} [∀ i, Fintype (V i)]

/-- A local choice is read as an actual typed vertex. -/
def typedAssignment (τ : J → I) (x : ∀ j, V (τ j)) : J → Sigma V :=
  fun j => ⟨τ j, x j⟩

/-- All assignments with at least one collision of actual vertices. -/
def noninjectiveTypedAssignments (τ : J → I) : Finset (∀ j, V (τ j)) :=
  Finset.univ.filter fun x => ¬ Function.Injective (typedAssignment τ x)

@[simp] theorem mem_noninjectiveTypedAssignments (τ : J → I) (x : ∀ j, V (τ j)) :
    x ∈ noninjectiveTypedAssignments (V := V) τ ↔ ¬ Function.Injective (typedAssignment τ x) := by
  simp only [noninjectiveTypedAssignments, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Equal-size clusters have a coordinatewise finite indexing bijection. -/
def uniformClusterAssignmentEquiv (τ : J → I) {n : ℕ}
    (hcard : ∀ i, Fintype.card (V i) = n) : (∀ j, V (τ j)) ≃ (J → Fin n) :=
  Equiv.piCongrRight fun j => (Fintype.equivFin (V (τ j))).trans (finCongr (hcard (τ j)))

omit [Fintype J] [DecidableEq J] in
/-- A collision of typed vertices remains a collision of their finite
indices. Different cluster types may introduce extra index collisions. -/
theorem injective_typedAssignment_of_uniform_indices (τ : J → I) {n : ℕ}
    (hcard : ∀ i, Fintype.card (V i) = n) (x : ∀ j, V (τ j))
    (hinj : Function.Injective (uniformClusterAssignmentEquiv τ hcard x)) :
    Function.Injective (typedAssignment τ x) := by
  intro j k heq
  apply hinj
  let index : Sigma V → Fin n :=
    fun z => ((Fintype.equivFin (V z.1)).trans (finCongr (hcard z.1))) z.2
  exact congrArg index heq

/-- The number of actual typed collisions is at most the ordinary birthday
count with the same number of choices per coordinate. -/
theorem card_noninjectiveTypedAssignments_le_uniform (τ : J → I) {n : ℕ}
    (hcard : ∀ i, Fintype.card (V i) = n) :
    (noninjectiveTypedAssignments (V := V) τ).card ≤
      (Finset.univ.filter fun x : J → Fin n => ¬ Function.Injective x).card := by
  apply Finset.card_le_card_of_injOn (uniformClusterAssignmentEquiv τ hcard)
  · intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hinj
    exact (mem_noninjectiveTypedAssignments (V := V) τ x).mp hx
      (injective_typedAssignment_of_uniform_indices τ hcard x hinj)
  · intro x _ y _ hxy
    exact (uniformClusterAssignmentEquiv τ hcard).injective hxy

/-- The normalized repeated-type collision bound is uniform over the
pattern's type map and the actual equal-size clusters. -/
theorem card_noninjectiveTypedAssignments_div_le (τ : J → I) {n : ℕ}
    (hn : 0 < n) (hcard : ∀ i, Fintype.card (V i) = n) :
    ((noninjectiveTypedAssignments (V := V) τ).card : ℝ) / (n : ℝ) ^ Fintype.card J ≤
      ((Fintype.card J).choose 2 : ℝ) / n := by
  have hcount : ((noninjectiveTypedAssignments (V := V) τ).card : ℝ) ≤
      ((Finset.univ.filter fun x : J → Fin n => ¬ Function.Injective x).card : ℝ) := by
    exact_mod_cast card_noninjectiveTypedAssignments_le_uniform τ hcard
  exact (div_le_div_of_nonneg_right hcount (pow_nonneg (Nat.cast_nonneg n) _)).trans
    (card_noninjective_uniform_div_le hn)

/-- At most `choose(m,2) * n^(m-1)` assignments have a typed collision. -/
theorem card_noninjectiveTypedAssignments_le (τ : J → I) {n : ℕ}
    (hn : 0 < n) (hcard : ∀ i, Fintype.card (V i) = n) :
    ((noninjectiveTypedAssignments (V := V) τ).card : ℝ) ≤
      ((Fintype.card J).choose 2 : ℝ) * (n : ℝ) ^ (Fintype.card J - 1) := by
  have h := card_noninjectiveTypedAssignments_div_le τ hn hcard
  by_cases hm : Fintype.card J = 0
  · simpa [hm] using h
  · have hmpos : 1 ≤ Fintype.card J := Nat.one_le_iff_ne_zero.mpr hm
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hb := (div_le_iff₀ (pow_pos hnR (Fintype.card J))).mp h
    apply hb.trans_eq
    have hp : (n : ℝ) ^ Fintype.card J =
        (n : ℝ) ^ (Fintype.card J - 1) * n := by
      rw [← pow_succ, Nat.sub_add_cancel hmpos]
    rw [hp]
    field_simp

/-- A family denser than the full collision budget contains a genuinely
injective map into the disjoint union of the clusters. -/
theorem exists_injective_typedAssignment_of_density (τ : J → I) {n : ℕ}
    (hn : 0 < n) (hcard : ∀ i, Fintype.card (V i) = n)
    (A : Finset (∀ j, V (τ j))) {c : ℝ}
    (hA : c * (n : ℝ) ^ Fintype.card J ≤ A.card)
    (hsmall : ((Fintype.card J).choose 2 : ℝ) / n < c) :
    ∃ x ∈ A, Function.Injective (typedAssignment τ x) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbad := (div_le_iff₀ (pow_pos hnR (Fintype.card J))).mp
    (card_noninjectiveTypedAssignments_div_le τ hn hcard)
  have hlt : ((noninjectiveTypedAssignments (V := V) τ).card : ℝ) < A.card :=
    (hbad.trans_lt (mul_lt_mul_of_pos_right hsmall (pow_pos hnR _))).trans_le hA
  obtain ⟨x, hx, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (noninjectiveTypedAssignments (V := V) τ).card < A.card by exact_mod_cast hlt)
  refine ⟨x, hx, ?_⟩
  simpa only [mem_noninjectiveTypedAssignments, not_not] using hgood

/-- The order threshold is chosen before all clusters, all type maps, and
all actual dense families, and retains isolated pattern vertices. -/
theorem exists_injective_typedAssignment_bound {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (I : Type v) (V : I → Type w) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) = n) → ∀ τ : J → I,
          ∀ A : Finset (∀ j, V (τ j)), c * (n : ℝ) ^ Fintype.card J ≤ A.card →
            ∃ x ∈ A, Function.Injective (typedAssignment τ x) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (((Fintype.card J).choose 2 : ℝ) / c + 1)
  have hratio : (0 : ℝ) ≤ ((Fintype.card J).choose 2 : ℝ) / c :=
    div_nonneg (Nat.cast_nonneg _) hc.le
  have hNpos : 0 < N := by
    exact_mod_cast (show (0 : ℝ) < N by linarith)
  refine ⟨N, hNpos, ?_⟩
  intro n hn I V _ hcard τ A hA
  have hnpos : 0 < n := hNpos.trans_le hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hratio' : ((Fintype.card J).choose 2 : ℝ) / c < n := by linarith
  have hsmall : ((Fintype.card J).choose 2 : ℝ) / n < c := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hnpos)).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hc).mp hratio'
  exact exists_injective_typedAssignment_of_density τ hnpos hcard A hA hsmall

end SingletonTransfer.Regularity.PartiteComplex
