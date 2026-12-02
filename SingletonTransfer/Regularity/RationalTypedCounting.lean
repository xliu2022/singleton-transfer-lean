module

public import SingletonTransfer.Regularity.RationalStrongCounting
public import SingletonTransfer.Regularity.TypedAssignmentCounts

/-! Explicit rational strong-counting cutoffs preserve actual injective
vertex assignments and all source isolates. -/

@[expose] public section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

/-- The complete birthday loss is at most half the counted density. -/
def rationalTypedCountingCutoff (h : ℕ) (c : ℚ) : ℕ :=
  ⌊(h.choose 2 : ℚ) / (c / 2)⌋₊ + 1

theorem rationalTypedCountingCutoff_pos (h : ℕ) (c : ℚ) :
    0 < rationalTypedCountingCutoff h c := Nat.succ_pos _

attribute [local instance] Classical.propDecidable

theorem rationalTypedCountingCutoff_budget (h : ℕ) {c : ℚ} (hc : 0 < c)
    (n : ℕ) (hn : rationalTypedCountingCutoff h c ≤ n) :
    (h.choose 2 : ℝ) / n ≤ (c : ℝ) / 2 := by
  have hnpos := (rationalTypedCountingCutoff_pos h c).trans_le hn
  have hf : (h.choose 2 : ℚ)/(c/2) < rationalTypedCountingCutoff h c := by
    simpa only [rationalTypedCountingCutoff, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one ((h.choose 2 : ℚ)/(c/2))
  have hsmallQ : (h.choose 2 : ℚ)/(c/2) < n := hf.trans_le (Nat.cast_le.mpr hn)
  have hsmall : (h.choose 2 : ℝ)/((c : ℝ)/2) < n := by exact_mod_cast hsmallQ
  apply (div_le_iff₀ (Nat.cast_pos.mpr hnpos)).mpr
  have hmul := (div_lt_iff₀ (show 0 < (c : ℝ)/2 by exact div_pos (Rat.cast_pos.mpr hc) (by norm_num))).mp hsmall
  exact (by simpa only [mul_comm] using hmul.le)

universe u v w
variable {J : Type u} [LinearOrder J] [Fintype J] {k : ℕ}

/-- The top tolerance, lower tolerance, test count and class order cutoff
are computable formulas in the rational densities and finite pattern. -/
theorem rational_strong_typed_counting
    (F : KGraph k J) (L : Finset (Finset J)) (hk : 0 < k)
    (hpos : ∀ Y ∈ L, 0 < Y.card) (hclosed : DownClosed L)
    (hL : ∀ Y ∈ L, Y.card < k)
    (hfaces : ∀ X ∈ F.edges, ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ L)
    {τmin : ℚ} (hτmin : 0 < τmin) (dlow : Finset J → ℚ)
    (hdlow : ∀ Y ∈ L, dlow Y ∈ Set.Ioc (0 : ℚ) 1)
    (n : ℕ)
    (hn : rationalTypedCountingCutoff (Fintype.card J)
      ((1/2 : ℚ)*τmin^F.edges.card*(∏ Y ∈ L, dlow Y)) ≤ n)
    (I : Type v) (V : I → Type w) [∀ i, Fintype (V i)] [DecidableEq (Sigma V)]
    (hcard : ∀ i, Fintype.card (V i) = n) (τ : J → I)
    (R : ∀ Y : Finset J, Finset (LocalVertices (fun j => V (τ j)) Y))
    (G : KGraph k (Sigma V)) (dtop : Finset J → ℝ)
    (hdtop : ∀ X ∈ F.edges, dtop X ∈ Set.Icc (τmin : ℝ) 1)
    (hlowreg : ∀ Y ∈ L, RegularOn (R Y) (lowerDomain R Y)
      (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card J)) (dlow Y : ℝ)
      (rationalLowerTolerance L.card (∏ Y ∈ L, dlow Y) : ℝ))
    (htopreg : ∀ X ∈ F.edges, RegularOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest (rationalCommonTestCount L F.edges.card τmin dlow)
        (⟨X, rfl⟩ : Face X.card J)) (dtop X)
      (rationalTopTolerance F.edges.card τmin : ℝ))
    (hhost : ∀ X ∈ F.edges, ∀ a ∈ R X, typedLocalEdge τ a ∈ G.edges) :
    ∃ E : Finset (KGraph.Embedding F G),
      (1/4 : ℝ)*(τmin : ℝ)^F.edges.card*(∏ Y ∈ L, (dlow Y : ℝ))*
        (n : ℝ)^Fintype.card J ≤ E.card ∧ ∀ f ∈ E, ∀ j, (f j).fst = τ j := by
  let c : ℚ := (1/2 : ℚ)*τmin^F.edges.card*(∏ Y ∈ L, dlow Y)
  have hc : 0 < c := mul_pos (mul_pos (by norm_num) (pow_pos hτmin _))
    (Finset.prod_pos fun Y hY => (hdlow Y hY).1)
  have hnpos : 0 < n := (rationalTypedCountingCutoff_pos _ c).trans_le hn
  let : ∀ i, Nonempty (V i) := fun i => Fintype.card_pos_iff.mp
    (by rw [hcard i]; exact hnpos)
  have ht := rational_strong_counting L F.edges hk hpos hclosed hL F.uniform hfaces
    hτmin dlow hdlow (fun j => V (τ j)) R dtop hdtop hlowreg htopreg
  have hvolume : (Fintype.card (∀ j, V (τ j)) : ℝ) = (n : ℝ)^Fintype.card J := by
    exact_mod_cast card_uniform_typed_assignments τ hcard
  have hbound : (c : ℝ)*(n : ℝ)^Fintype.card J ≤ (globalDomain R (L ∪ F.edges)).card := by
    have hcEq : (c : ℝ) = (1/2 : ℝ)*(τmin : ℝ)^F.edges.card*(∏ Y ∈ L, (dlow Y : ℝ)) := by
      simp only [c, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        Rat.cast_pow, Rat.cast_prod]
    rw [hcEq, ← hvolume]
    exact ht.2
  let A := (globalDomain R (L ∪ F.edges)).filter fun x => Function.Injective (typedAssignment τ x)
  have hgood : (1/4 : ℝ)*(τmin : ℝ)^F.edges.card*(∏ Y ∈ L, (dlow Y : ℝ))*
      (n : ℝ)^Fintype.card J ≤ A.card := by
    have hb := card_injective_typedAssignments_ge_half τ hnpos hcard
      (globalDomain R (L ∪ F.edges)) hbound (rationalTypedCountingCutoff_budget _ hc n hn)
    convert hb using 1
    · simp only [c, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        Rat.cast_pow, Rat.cast_prod]
      ring
    · congr 2
      ext x
      simp only [A, Finset.mem_filter]
  have hinj : ∀ x ∈ A, Function.Injective (typedAssignment τ x) :=
    fun _ hx => (Finset.mem_filter.mp hx).2
  have hedge : ∀ x ∈ A, ∀ X ∈ F.edges,
      typedLocalEdge τ (globalRestrict x X) ∈ G.edges := by
    intro x hx X hX
    exact hhost X hX _ ((mem_globalDomain R (L ∪ F.edges) x).mp
      (Finset.mem_filter.mp hx).1 X (Finset.mem_union_right L hX))
  refine ⟨typedEmbeddingFamily F G τ A hinj hedge, ?_, ?_⟩
  · rw [card_typedEmbeddingFamily]
    exact hgood
  · exact fun _ hf => typedEmbeddingFamily_fst F G τ A hinj hedge hf

end SingletonTransfer.Regularity.PartiteComplex
