module

public import SingletonTransfer.Regularity.PairHostGeometryRehost
public import SingletonTransfer.Regularity.OrdinalHostCoordinates

/-!
# Numerical equal subdivision of actual old classes

Every old class is split into a fixed positive number of equally sized
injected children. Only its remainder is omitted. The number of children is
fixed before the actual input, and a numerical order cutoff makes that
remainder as small as requested while meeting a later inner order cutoff.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open ComplexPartition VertexRefinement PartiteComplex

universe u v w

attribute [local instance] Classical.propDecidable

namespace ComplexPartition

variable {I : Type v} [Fintype I] {V : I → Type u} {a : ℕ → ℕ}

/-- An arbitrary actual vertex colouring defines an initial unary hierarchy. -/
def Labeling.ofUnaryColour (f : ∀ i, V i → Fin (a 1)) : Labeling V 1 a where
  label Y x :=
    ⟨(f (unaryIndex Y) (x ⟨unaryIndex Y, unaryIndex_mem Y⟩)).val, by
      have hcard : Y.val.card = 1 := by
        have h := (mem_completeFaces 1 Y.val).mp Y.property
        omega
      simpa only [hcard] using
        (f (unaryIndex Y) (x ⟨unaryIndex Y, unaryIndex_mem Y⟩)).isLt⟩

@[simp] theorem Labeling.unaryColour_ofUnaryColour
    (f : ∀ i, V i → Fin (a 1)) (i : I) (x : V i) :
    (Labeling.ofUnaryColour f).unaryColour i x = f i x := by
  have hi : unaryIndex (unaryFace i) = i :=
    Finset.mem_singleton.mp (unaryIndex_mem (unaryFace i))
  let i₀ : ({i} : Finset I) :=
    ⟨unaryIndex (unaryFace i), unaryIndex_mem (unaryFace i)⟩
  have hi₀ : i₀ = ⟨i, Finset.mem_singleton_self i⟩ := Subtype.ext hi
  apply Fin.ext
  change (f i₀.val (LocalVertices.singletonAssignment i x i₀)).val = _
  rw [hi₀]
  rfl

end ComplexPartition

namespace VertexRefinement

/-- The actual common vertex type of each numerical subdivision child. -/
def EqualSubdivisionVertex (m K n : ℕ) (_ : Fin (m * K)) : Type u :=
  ULift.{u} (Fin (n / K))

instance equalSubdivisionVertexFintype (m K n : ℕ) (j : Fin (m * K)) :
    Fintype (EqualSubdivisionVertex.{u} m K n j) := inferInstanceAs
      (Fintype (ULift.{u} (Fin (n / K))))

@[simp] theorem card_equalSubdivisionVertex (m K n : ℕ) (j : Fin (m * K)) :
    Fintype.card (EqualSubdivisionVertex.{u} m K n j) = n / K := by
  rw [Fintype.card_eq_nat_card]
  change Nat.card (ULift.{u} (Fin (n / K))) = n / K
  rw [Nat.card_ulift, Nat.card_fin]

/-- Numerical child indices remember exactly their old parent and slice. -/
def equalSubdivisionCoordinates (m K n : ℕ) :
    (Sigma (EqualSubdivisionVertex.{u} m K n)) ≃
      (Σ _ : Fin m, Fin K × ULift.{u} (Fin (n / K))) :=
  (Equiv.sigmaEquivProd (Fin (m * K)) (ULift.{u} (Fin (n / K)))).trans
    ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
      ((Equiv.prodAssoc (Fin m) (Fin K) (ULift.{u} (Fin (n / K)))).trans
        (Equiv.sigmaEquivProd (Fin m) (Fin K × ULift.{u} (Fin (n / K)))).symm))

variable {m K n : ℕ} {V : Fin m → Type u} [∀ i, Fintype (V i)]

/-- Each parent contains the stated number of disjoint actual equal slices. -/
def equalSubdivisionEmbedding (hsize : ∀ i, Fintype.card (V i) = n) :
    Sigma (EqualSubdivisionVertex.{u} m K n) ↪ Sigma V :=
  (equalSubdivisionCoordinates m K n).toEmbedding.trans
    (Function.Embedding.sigmaMap (Function.Embedding.refl _) fun i =>
      Classical.choice (Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_ulift, Fintype.card_fin]
        change K * (n / K) ≤ Fintype.card (V i)
        rw [hsize i]
        exact Nat.mul_div_le n K)))

/-- The numerical subdivision never mixes old parent classes. -/
theorem equalSubdivisionEmbedding_parent
    (hsize : ∀ i, Fintype.card (V i) = n)
    (j : Fin (m * K)) (x : EqualSubdivisionVertex.{u} m K n j) :
    (equalSubdivisionEmbedding hsize ⟨j, x⟩).1 = (finProdFinEquiv.symm j).1 := rfl

/-- Only the genuine remainder from each old class is discarded. -/
theorem card_equalSubdivision_discard
    (hsize : ∀ i, Fintype.card (V i) = n) :
    (embeddingDiscard (equalSubdivisionEmbedding (K := K) hsize)).card = m * (n % K) := by
  have hhost : Fintype.card (Sigma V) = m * n := by
    simp only [Fintype.card_sigma, hsize, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have hsub : Fintype.card (Sigma (EqualSubdivisionVertex.{u} m K n)) =
      m * K * (n / K) := by
    simp only [Fintype.card_sigma, card_equalSubdivisionVertex, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have hpartition := card_embeddingDiscard_add_retained
    (equalSubdivisionEmbedding (K := K) hsize)
  rw [hhost, hsub] at hpartition
  have hdiv := Nat.mod_add_div n K
  nlinarith

/-- The discarded mass is measured in the actual original host. -/
theorem equalSubdivision_discard_le (hK : 0 < K)
    (hsize : ∀ i, Fintype.card (V i) = n) {ρ : ℝ}
    (hbudget : (K : ℝ) ≤ ρ * n) :
    ((embeddingDiscard (equalSubdivisionEmbedding (K := K) hsize)).card : ℝ) ≤
      ρ * Fintype.card (Sigma V) := by
  rw [card_equalSubdivision_discard hsize, Nat.cast_mul]
  have hmod : ((n % K : ℕ) : ℝ) ≤ K := Nat.cast_le.mpr (Nat.mod_lt n hK).le
  have hhost : Fintype.card (Sigma V) = m * n := by
    simp only [Fintype.card_sigma, hsize, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  calc
    (m : ℝ) * (n % K : ℕ) ≤ m * K := mul_le_mul_of_nonneg_left hmod (Nat.cast_nonneg _)
    _ ≤ m * (ρ * n) := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _)
    _ = ρ * Fintype.card (Sigma V) := by rw [hhost, Nat.cast_mul]; ring

/-- One numerical old-order cutoff pays both the inner order and all
discarded remainders, independently of the actual vertex classes. -/
theorem exists_equalSubdivision_threshold (K L : ℕ) (hK : 0 < K)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      L ≤ n / K ∧ (K : ℝ) ≤ ρ * n := by
  obtain ⟨B, hB⟩ := exists_nat_gt ((K : ℝ) / ρ)
  refine ⟨max 1 (max (K * L) B), Nat.zero_lt_one.trans_le (Nat.le_max_left _ _), ?_⟩
  intro n hn
  have hKL : K * L ≤ n := (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hn)
  have hBn : B ≤ n := (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hn)
  refine ⟨(Nat.le_div_iff_mul_le hK).mpr (by simpa only [Nat.mul_comm] using hKL), ?_⟩
  have hratio : (K : ℝ) / ρ ≤ n := hB.le.trans (Nat.cast_le.mpr hBn)
  simpa only [mul_comm (n : ℝ)] using (div_le_iff₀ hρ).mp hratio

end VertexRefinement

end SingletonTransfer.Regularity
