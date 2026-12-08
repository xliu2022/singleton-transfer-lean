module

public import SingletonTransfer.Structure.Stability
public import SingletonTransfer.Structure.CleanupEdit

/-!
# Pulling arbitrary comparison graphs back through a finite lift

This is the finite reduction used in the reverse stability argument.  Its
explicit hypotheses are the near-extremal lifting and inverse edit estimates;
the actual canonical joins must discharge those hypotheses before it yields
the manuscript's unconditional stability transfer.  The comparisons in the
target are unrestricted and the source comparisons are actual finite
minimizers, selected independently at each order.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Filter
open scoped Topology

universe u v w z
variable {k : ℕ} {ι : Type u} {C : ι → Type v} {κ : Type w} {E : κ → Type z}
  [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem stableWith_of_nearExtremal_lift
    (F : ∀ i, KGraph k (C i)) (H : ∀ i, KGraph k (E i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty)
    (N : ℕ → ℕ) (J : (n : ℕ) → KGraph k (Fin n) → KGraph k (Fin (N n)))
    (hlift : ∀ (n : ℕ → ℕ) (B : (j : ℕ) → KGraph k (Fin (n j))),
      NearExtremal F n B → (∀ j, HomFreeFamily F (B j)) →
        NearExtremal H (fun j => N (n j)) (fun j => J (n j) (B j)))
    {K : ℝ} (hK : 0 ≤ K) (N₀ : ℕ)
    (hlower : ∀ n, N₀ ≤ n → ∀ B D : KGraph k (Fin n),
      HomFreeFamily F B → HomFreeFamily F D →
        editDistance B D ≤ K * editDistance (J n B) (J n D))
    {t : ℕ} (hstable : StableWith H t) : StableWith F t := by
  obtain ⟨ht, P, hP⟩ := hstable
  let T : (n : ℕ) → Fin t → KGraph k (Fin n) :=
    fun n i => closestHomFreeLift F hF (J n) (P (N n) i)
  refine ⟨ht, T, ?_⟩
  intro n G hG
  let B : (j : ℕ) → KGraph k (Fin (n j)) := fun j => homFreeCore F hF (G j)
  have hB : NearExtremal F n B := hG.homFreeCore hk hF
  have hBF : ∀ j, HomFreeFamily F (B j) :=
    fun j => (homFreeCore_spec F hF (G j)).2.1
  have hJP := hP (fun j => N (n j)) (fun j => J (n j) (B j)) (hlift n B hB hBF)
  have hbound : ∀ᶠ j in atTop,
      comparisonDistance (T (n j)) (B j) ≤
        (2 * K) * comparisonDistance (P (N (n j))) (J (n j) (B j)) := by
    filter_upwards [hG.1.eventually (eventually_ge_atTop N₀)] with j hj
    obtain ⟨i, hi⟩ := exists_comparisonDistance_eq (P (N (n j))) (J (n j) (B j)) ht
    have hmin := editDistance_closestHomFreeLift F hF (J (n j)) (P (N (n j)) i)
      (B j) (hBF j)
    have hlo := hlower (n j) hj (B j) (T (n j) i) (hBF j)
      (closestHomFreeLift_spec F hF (J (n j)) (P (N (n j)) i)).1
    have hm := mul_le_mul_of_nonneg_left hmin hK
    rw [hi]
    calc
      _ ≤ editDistance (B j) (T (n j) i) := comparisonDistance_le _ _ i
      _ ≤ K * editDistance (J (n j) (B j)) (J (n j) (T (n j) i)) := hlo
      _ ≤ K * (2 * editDistance (J (n j) (B j)) (P (N (n j)) i)) := hm
      _ = _ := by ring
  have hcompB : Tendsto (fun j => comparisonDistance (T (n j)) (B j)) atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun j => comparisonDistance_nonneg _ _)
      hbound (by simpa only [mul_zero] using hJP.const_mul (2 * K))
  have hclean := tendsto_editDistance_homFreeCore F hk hF n G hG.1 hG.2.1
  exact squeeze_zero (fun j => comparisonDistance_nonneg _ _)
    (fun j => comparisonDistance_triangle (T (n j)) (G j) (B j) ht)
    (by simpa only [add_zero] using hclean.add hcompB)

end SingletonTransfer.KGraph
