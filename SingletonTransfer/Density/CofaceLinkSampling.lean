module

public import SingletonTransfer.Density.FaceSampling
public import SingletonTransfer.Palette.CoordinateDegreeCapacity
public import SingletonTransfer.Reduced.Extensions

/-!
# Exact conditional means of links in the random face construction

Once the base face color is fixed, adjoining a vertex reads one genuine
coordinate section of the palette. Summing over a vertex set gives the
exact conditional expected link size. A supported minimum coordinate
degree therefore supplies a link expectation with only the unavoidable
loss from vertices already in the base face.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

universe u
variable {k : ℕ} {V : Type u} [DecidableEq V]

def cofaceLink (G : KGraph k V) (b : Face (k - 1) V) (A : Finset V) : Finset V :=
  (A \ b.val).filter fun v => insert v b.val ∈ G.edges

theorem cofaceLink_card_le (G : KGraph k V) (b : Face (k - 1) V) (A : Finset V) :
    (cofaceLink G b A).card ≤ A.card :=
  (Finset.card_filter_le _ _).trans (Finset.card_le_card Finset.sdiff_subset)

end SingletonTransfer.KGraph

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel ReducedGraph

universe u v
variable {k : ℕ} {V : Type u} {C : Type v}
  [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

theorem fixed_mean_coface_edge (P : Palette k C) (hk : 0 < k)
    {w : C → ℝ} (hw : IsProbabilityWeight w)
    (b : Face (k - 1) V) (v : V) (hv : v ∉ b.val) (c : C) :
    (∑ χ : Face (k - 1) V → C, fixedWeight w b c χ *
      (if insert v b.val ∈ (P.graphOfFaceColours χ).edges then 1 else 0)) =
      conditionalDegree P w (extensionPosition hk b v hv) c := by
  let E := extensionFace hk b v hv
  let e : Fin k ↪ Face (k - 1) V :=
    ⟨KGraph.faceTuple E.val E.property, KGraph.faceTuple_injective E.val E.property⟩
  have hread : e (extensionPosition hk b v hv) = b :=
    faceTuple_extensionPosition hk b v hv
  have h := sum_fixedWeight_mul_restrict_hit hw e (extensionPosition hk b v hv) c
    (fun t => if t ∈ P.tuples then 1 else 0)
  rw [hread] at h
  have hcard : (insert v b.val).card = k := E.property
  calc
    _ = ∑ χ : Face (k - 1) V → C, fixedWeight w b c χ *
        (if χ ∘ e ∈ P.tuples then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro χ _
      simp only [mem_graphOfFaceColours P χ _ hcard]
      rfl
    _ = ∑ t : Fin k → C, fixedWeight w (extensionPosition hk b v hv) c t *
        (if t ∈ P.tuples then 1 else 0) := h
    _ = _ := by
      rw [← fixedSuccess_tuples_eq_conditionalDegree]
      unfold fixedSuccess
      simp only [mul_ite, mul_one, mul_zero]
      exact Finset.sum_ite_mem_eq _ _

theorem fixed_mean_cofaceLink (P : Palette k C) (hk : 0 < k)
    {w : C → ℝ} (hw : IsProbabilityWeight w)
    (b : Face (k - 1) V) (A : Finset V) (c : C) :
    (∑ χ : Face (k - 1) V → C, fixedWeight w b c χ *
      ((P.graphOfFaceColours χ).cofaceLink b A).card) =
      ∑ v : ↥(A \ b.val), conditionalDegree P w
        (extensionPosition hk b v.val (Finset.mem_sdiff.mp v.property).2) c := by
  have hcount (χ : Face (k - 1) V → C) :
      (((P.graphOfFaceColours χ).cofaceLink b A).card : ℝ) =
        ∑ v ∈ A \ b.val,
          if insert v b.val ∈ (P.graphOfFaceColours χ).edges then (1 : ℝ) else 0 := by
    simp only [KGraph.cofaceLink, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  simp_rw [hcount, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro v _
  exact fixed_mean_coface_edge P hk hw b v.val (Finset.mem_sdiff.mp v.property).2 c

/-- At every positive base color, the conditional link expectation loses
at most `k-1` vertices from the desired density bound. -/
theorem fixed_mean_cofaceLink_lower (P : Palette k C) (hk : 0 < k)
    {w : C → ℝ} (hw : IsProbabilityWeight w) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hd : P.CoordinateDegreeAtLeast w d)
    (b : Face (k - 1) V) (A : Finset V) {c : C} (hc : 0 < w c) :
    d * A.card - (k - 1 : ℕ) ≤
      ∑ χ : Face (k - 1) V → C, fixedWeight w b c χ *
        ((P.graphOfFaceColours χ).cofaceLink b A).card := by
  have hmean : d * ((A \ b.val).card : ℝ) ≤
      ∑ χ : Face (k - 1) V → C, fixedWeight w b c χ *
        ((P.graphOfFaceColours χ).cofaceLink b A).card := by
    rw [fixed_mean_cofaceLink P hk hw]
    calc
      _ = ∑ _v : ↥(A \ b.val), d := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => hd _ c hc)
  have hcard : A.card ≤ (A \ b.val).card + (k - 1) := by
    have hsplit := Finset.card_sdiff_add_card_inter A b.val
    have hinter := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := b.val))
    rw [b.property] at hinter
    omega
  have hcardR : (A.card : ℝ) ≤ ((A \ b.val).card : ℝ) + (k - 1 : ℕ) := by
    exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_left hcardR hd0
  have hlast := mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg (k - 1) : (0 : ℝ) ≤ _)
  calc
    _ ≤ d * ((A \ b.val).card : ℝ) := by nlinarith only [hmul, hlast]
    _ ≤ _ := hmean

end SingletonTransfer.Palette
