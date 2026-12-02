module

public import SingletonTransfer.Regularity.UniformParentBlocks
public import Mathlib.Data.Rat.Floor

/-! Explicit rational monochromatic-block complexity, before every
terminal class-order and divisibility request. -/

@[expose] public section

namespace SingletonTransfer.Regularity.ParentBlocks

open scoped BigOperators
universe u v w

/-- A deterministic block scale pays both colors and discarded vertices. -/
def rationalParentBlockCount (b : ℕ) (ρ : ℚ) : ℕ :=
  max (b+2) (⌊((b : ℚ)+1)/ρ⌋₊+1)

def rationalParentCountBound (p b : ℕ) (ρ : ℚ) : ℕ :=
  max 1 (p*(2*rationalParentBlockCount b ρ))

theorem rationalParentBlockCount_pos (b : ℕ) (ρ : ℚ) :
    0 < rationalParentBlockCount b ρ :=
  (by omega : 0 < b+2).trans_le (Nat.le_max_left _ _)

theorem rationalParentBlockCount_budget (b : ℕ) (ρ : ℚ) :
    1+b+1 ≤ rationalParentBlockCount b ρ := by
  have h := Nat.le_max_left (b+2) (⌊((b : ℚ)+1)/ρ⌋₊+1)
  unfold rationalParentBlockCount
  omega

theorem rationalParentBlockCount_discard (b : ℕ) {ρ : ℚ} (hρ : 0 < ρ) :
    (b : ℝ)+1 ≤ (ρ : ℝ)*rationalParentBlockCount b ρ := by
  have hf : ((b : ℚ)+1)/ρ < (⌊((b : ℚ)+1)/ρ⌋₊+1 : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (((b : ℚ)+1)/ρ)
  have hq : (b : ℚ)+1 ≤ ρ*rationalParentBlockCount b ρ := by
    have hb := hf.le.trans (Nat.cast_le.mpr (Nat.le_max_right (b+2) _))
    simpa only [mul_comm, rationalParentBlockCount] using (div_le_iff₀ hρ).mp hb
  exact_mod_cast hq

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The complete actual block conclusion at fixed numerical complexity. -/
def ParentBlockBound (p b : ℕ) (ρ : ℝ) (K T : ℕ) : Prop :=
∀ (D : ℕ), 0 < D → ∀ order : ℕ → ℕ,
  ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ∀ (I : Type u) [Fintype I], Fintype.card I ≤ p →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ (C : Type w) [Fintype C], Fintype.card C ≤ b →
          ∀ f : ∀ i, V i → C,
            ∃ P : ∀ i, InitialVertexPartition ∅ (f i) (initialBlockSize n K D),
              (∀ i, 1 ≤ (P i).count ∧ (P i).count ≤ 2 * K) ∧
              Fintype.card (Index P) ≤ T ∧
              Function.Surjective (parent P) ∧
              (∀ j, Fintype.card (VertexClass P j) = initialBlockSize n K D) ∧
              0 < initialBlockSize n K D ∧
              D ∣ initialBlockSize n K D ∧
              order (Fintype.card (Index P)) ≤ initialBlockSize n K D ∧
              Function.Injective (VertexRefinement.vertexMap
                (parent P) (coordinateEmbedding P)) ∧
              (∀ j x, f (parent P j) (coordinateEmbedding P j x) =
                (P j.1).colour j.2) ∧
              (∀ i, (VertexRefinement.parentVertices
                (W := VertexClass P) (parent P) i).card +
                  (P i).exceptional.card = n) ∧
              Fintype.card (Sigma (VertexClass P)) +
                (∑ i, (P i).exceptional.card) = Fintype.card (Sigma V) ∧
              ((∑ i, (P i).exceptional.card : ℕ) : ℝ) ≤
                ρ * Fintype.card (Sigma V)

theorem parentBlockBound_of_budgets (p b K : ℕ) {ρ : ℝ}
    (hK : 0 < K) (hbudget : 1+b+1 ≤ K) (hKrho : (b : ℝ)+1 ≤ ρ*K) :
    ParentBlockBound.{u,v,w} p b ρ K (max 1 (p*(2*K))) := by
  let T := max 1 (p*(2*K))
  intro D hD order
  let M := (Finset.range (T + 1)).sup order
  let N := initialVertexThreshold K D M
  refine ⟨N, initialVertexThreshold_pos hK hD, ?_⟩
  intro n hn I instI hI V instV hsize C instC hC f
  have hKD : K * D ≤ n := by
    dsimp only [N, initialVertexThreshold] at hn
    nlinarith
  have hh := initialBlockSize_pos hK hD hKD
  let P := partitions f (initialBlockSize n K D) hh
  have hupper := mul_initialBlockSize_le n K D
  have hlower := le_two_mul_initialBlockSize hK hD hKD
  have hcounts (i : I) : 1 ≤ (P i).count ∧ (P i).count ≤ 2 * K := by
    constructor
    · apply (P i).min_count_le (K := K) (by simp) (by simpa only [hsize i] using hupper)
      omega
    · apply (P i).count_le_of_volume
      simpa only [hsize i] using hlower
  have hcount : Fintype.card (Index P) ≤ T := by
    calc
      _ = ∑ i, (P i).count := card_index_eq_sum P
      _ ≤ ∑ _i : I, 2 * K := Finset.sum_le_sum (fun i _ => (hcounts i).2)
      _ = Fintype.card I * (2 * K) := by simp
      _ ≤ p * (2 * K) := Nat.mul_le_mul_right _ hI
      _ ≤ T := Nat.le_max_right _ _
  have horder : order (Fintype.card (Index P)) ≤ M :=
    Finset.le_sup (f := order) (Finset.mem_range.mpr (Nat.lt_succ_of_le hcount))
  have hdiscard (i : I) : ((P i).exceptional.card : ℝ) ≤ ρ * Fintype.card (V i) :=
    (P i).exceptional_le_mul hK (by simp) hC
      (by simpa only [hsize i] using hupper) hKrho
  refine ⟨P, hcounts, hcount, ?_, card_vertexClass P, hh,
    initialBlockSize_dvd n K D,
    horder.trans (initialBlockSize_ge_core_bound hK hD hn),
    vertexMap_injective P, coordinate_colour P, ?_, total_volume_identity P, ?_⟩
  · intro i
    exact ⟨⟨i, ⟨0, (hcounts i).1⟩⟩, rfl⟩
  · intro i
    simpa only [hsize i] using parent_volume_identity P i
  · push_cast
    calc
      _ ≤ ∑ i, ρ * Fintype.card (V i) := Finset.sum_le_sum (fun i _ => hdiscard i)
      _ = _ := by rw [← Finset.mul_sum, Fintype.card_sigma, Nat.cast_sum]


theorem rationalParentCountBound_spec (p b : ℕ) {ρ : ℚ} (hρ : 0 < ρ) :
    ParentBlockBound.{u,v,w} p b (ρ : ℝ) (rationalParentBlockCount b ρ)
      (rationalParentCountBound p b ρ) :=
  parentBlockBound_of_budgets p b _ (rationalParentBlockCount_pos b ρ)
    (rationalParentBlockCount_budget b ρ) (rationalParentBlockCount_discard b hρ)

end
end SingletonTransfer.Regularity.ParentBlocks
