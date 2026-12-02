module

public import SingletonTransfer.Weighted.AlignedSampling
public import SingletonTransfer.Palette.CliqueAvoidance
public import SingletonTransfer.Palette.Product
public import Mathlib.Data.Fintype.EquivFin

/-!
# Good complete profiles from actual clique distributions

Independent sampling of one complete tuple in each coordinate produces a
complete tuple in the product palette along aligned positions. A small bad set
leaves enough good positions in a positive-weight sample. This works for the
empty coordinate family as well.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w z y

variable {ι : Type u} {X : ι → Type v} {k n h : ℕ}
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Complete coordinate tuples remain complete when their positions are
aligned in the actual product palette. -/
theorem isCompleteTuple_alignedPoint (P : ∀ i, Palette k (X i))
    {ξ : ∀ i, Fin n → X i} (hξ : ∀ i, IsCompleteTuple (P i) (ξ i)) :
    IsCompleteTuple (pi P) (alignedPoint ξ) := by
  intro e
  exact mem_pi.mpr fun i => hξ i e

/-- The data-set estimate obtained from one rainbow forbidden palette.
The supported samples contain at most `h - 1` positions outside the roots. -/
theorem data_mass_mul_le_of_complete_marginals
    {U : Type w} {W : Type z} [Fintype U] [DecidableEq U] [Fintype W]
    (P : ∀ i, Palette k (X i)) {T : Palette k U} {J : Palette k W}
    {ν : ∀ i, (Fin n → X i) → ℝ} {μ : ∀ i, X i → ℝ}
    (hν : ∀ i, IsProbabilityWeight (ν i))
    (hcomplete : ∀ i t, ν i t ≠ 0 → IsCompleteTuple (P i) t)
    (hmarg : ∀ i a x, (∑ t, if t a = x then ν i t else 0) = μ i x)
    (f : Hom (pi P) T) (hJ : J.Rainbow) (R : Finset U)
    (hfree : (T.induce Rᶜ).HomFree J) (hcard : Fintype.card W ≤ h) :
    (n : ℝ) * mass (piWeight μ) (Finset.univ.filter (fun x => f x ∉ R)) ≤
      (h : ℝ) - 1 := by
  classical
  apply aligned_mass_mul_le_of_count_le hν hmarg
  intro ξ hξ
  have hrows (i : ι) : IsCompleteTuple (P i) (ξ i) := by
    exact hcomplete i (ξ i)
      ((Finset.prod_ne_zero_iff.mp hξ) i (Finset.mem_univ i))
  have hclique := isCompleteTuple_alignedPoint P hrows
  have hpositions := card_positions_outside_lt_of_homFree f hclique hJ R hfree
  have heq : alignedPositions (Finset.univ.filter (fun x => f x ∉ R)) ξ =
      Finset.univ.filter (fun a : Fin n => f (alignedPoint ξ a) ∉ R) := by
    ext a
    simp only [mem_alignedPositions, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [heq]
  have hc : (Finset.univ.filter (fun a : Fin n => f (alignedPoint ξ a) ∉ R)).card + 1 ≤ h :=
    Nat.succ_le_of_lt (lt_of_lt_of_le hpositions hcard)
  have hcR : ((Finset.univ.filter
      (fun a : Fin n => f (alignedPoint ξ a) ∉ R)).card : ℝ) + 1 ≤ h := by
    exact_mod_cast hc
  linarith

/-- Coordinate homomorphisms may first enlarge the source palettes, including
the inclusions of positive-weight supports into the full color sets. -/
theorem data_mass_le_of_complete_marginals
    {Y : ι → Type w} {U : Type z} {W : Type y}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    [Fintype U] [DecidableEq U] [Fintype W]
    (P : ∀ i, Palette k (X i)) (E : ∀ i, Palette k (Y i))
    {T : Palette k U} {J : Palette k W}
    {ν : ∀ i, (Fin n → X i) → ℝ} {μ : ∀ i, X i → ℝ}
    (hν : ∀ i, IsProbabilityWeight (ν i))
    (hcomplete : ∀ i t, ν i t ≠ 0 → IsCompleteTuple (P i) t)
    (hmarg : ∀ i a x, (∑ t, if t a = x then ν i t else 0) = μ i x)
    (f : ∀ i, Hom (P i) (E i)) (φ : Hom (pi E) T)
    (hJ : J.Rainbow) (R : Finset U) (hfree : (T.induce Rᶜ).HomFree J)
    (hcard : Fintype.card W ≤ h) (hn : 0 < n) :
    mass (piWeight μ) (Finset.univ.filter (fun x => φ (fun i => f i (x i)) ∉ R)) ≤
      ((h : ℝ) - 1) / (n : ℝ) := by
  let F : Hom (pi P) T := φ.comp (piHom (fun i => (f i).comp (evalHom P i)))
  have hbound := data_mass_mul_le_of_complete_marginals
    P hν hcomplete hmarg F hJ R hfree hcard
  apply (le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).2
  have hsets : Finset.univ.filter (fun x => F x ∉ R) =
      Finset.univ.filter (fun x => φ (fun i => f i (x i)) ∉ R) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hsets] at hbound
  simpa only [mul_comm] using hbound

/-- Choose `h` profiles outside the bad set, with every coordinate row an
actual complete tuple. All randomness is supplied by the finite distributions
`ν`; no independence or sampling-existence hypothesis is used. -/
theorem exists_complete_profiles_avoiding (P : ∀ i, Palette k (X i))
    {ν : ∀ i, (Fin n → X i) → ℝ} {μ : ∀ i, X i → ℝ}
    (hν : ∀ i, IsProbabilityWeight (ν i))
    (hcomplete : ∀ i t, ν i t ≠ 0 → IsCompleteTuple (P i) t)
    (hmarg : ∀ i a x, (∑ t, if t a = x then ν i t else 0) = μ i x)
    (hh : 0 < h) (hsize : 2 * h ≤ n)
    (B : Finset (∀ i, X i)) (hB : mass (piWeight μ) B < 1 / 2) :
    ∃ w : Fin h → (∀ i, X i),
      (∀ i, IsCompleteTuple (P i) (fun a => w a i)) ∧ ∀ a, w a ∉ B := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsizeR : (2 : ℝ) * h ≤ n := by exact_mod_cast hsize
  have hmean : mean (piWeight ν)
      (fun ξ => ((alignedPositions B ξ).card : ℝ)) < (n : ℝ) - h := by
    rw [mean_card_alignedPositions hmarg]
    calc
      (n : ℝ) * mass (piWeight μ) B < (n : ℝ) * (1 / 2) :=
        mul_lt_mul_of_pos_left hB hn
      _ ≤ (n : ℝ) - h := by linarith
  obtain ⟨ξ, hξ, hbad⟩ := exists_pos_weight_of_mean_lt (isProbabilityWeight_pi hν) hmean
  let G : Finset (Fin n) := (alignedPositions B ξ)ᶜ
  have hsplit : (alignedPositions B ξ).card + G.card = n := by
    simpa only [G, Fintype.card_fin] using
      Finset.card_add_card_compl (alignedPositions B ξ)
  have hsplitR : ((alignedPositions B ξ).card : ℝ) + (G.card : ℝ) = n := by
    exact_mod_cast hsplit
  have hG : h ≤ G.card := by
    exact_mod_cast (show (h : ℝ) ≤ (G.card : ℝ) by linarith)
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin h) (s := G) (by simpa only [Fintype.card_fin] using hG)
  refine ⟨fun a => alignedPoint ξ (e a), ?_, ?_⟩
  · intro i a
    have hνi : ν i (ξ i) ≠ 0 := by
      exact (Finset.prod_ne_zero_iff.mp (ne_of_gt hξ)) i (Finset.mem_univ i)
    exact hcomplete i (ξ i) hνi (a.trans e)
  · intro a
    have hgood : e a ∉ alignedPositions B ξ := Finset.mem_compl.mp (he ⟨a, rfl⟩)
    exact fun hb => hgood (mem_alignedPositions.mpr hb)

end SingletonTransfer.Palette
