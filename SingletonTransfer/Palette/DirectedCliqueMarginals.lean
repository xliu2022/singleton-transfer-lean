module

public import SingletonTransfer.Palette.DirectedCoordinateDegree
public import SingletonTransfer.Theorems.ExactCliqueMarginals
public import SingletonTransfer.Theorems.SelectorSampling
public import SingletonTransfer.Constructions.DirectedJoinPartition

/-! Complete directed subrelations with exact uniform marginals, and the actual
injectively free data-class bound in their products. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel Reduced.Sampling Finset
open scoped BigOperators

universe u v w z
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

theorem exists_directed_complete_marginals (P : Palette 3 V) (hR : P.Rainbow)
    {r : ℝ} (hr : 0 ≤ r) (hP : P.HasMinCodegree ((1-r)*Fintype.card V))
    (hn : 0 < Fintype.card V) (T : ℕ) (hT : 3 ≤ T)
    (hsmall : 6*(T : ℝ)*(T.choose 3 : ℝ)*(r+1/Fintype.card V) < 1) :
    ∃ ν : (Fin T → V) → ℝ, IsProbabilityWeight ν ∧
      (∀ t, ν t ≠ 0 → Function.Injective t ∧ IsCompleteTuple P t) ∧
      ∀ j x, (∑ t, if t j = x then ν t else 0) = uniformWeight V x := by
  let instV : Nonempty V := Fintype.card_pos_iff.mp hn
  apply exists_exact_clique_marginals P hR (by decide) hT isProbabilityWeight_uniformWeight
    (δ := r+1/Fintype.card V)
  · intro x hx
    have hdeg := hP.coordinateDegree_uniform hr hn
    have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin 3)))
      (fun s _ => hdeg s x hx)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    norm_num only [Nat.cast_ofNat]
    linarith only [hsum]
  · convert hsmall using 1
    norm_num

omit [Fintype V] in
theorem JoinPartition.card_data_positions_lt {κ : Type v} {C : κ → Type w}
    {F : ∀ i, Palette 3 (C i)} {Q : Palette 3 V} {A : Type z}
    (P : JoinPartition F Q A) {i : κ} [Fintype (C i)] (hF : (F i).Rainbow)
    {T : ℕ} {t : Fin T → V} (ht : IsCompleteTuple Q t) (hi : Function.Injective t) :
    (univ.filter (fun j : Fin T => P.color (t j) = none)).card < Fintype.card (C i) := by
  classical
  by_contra hn
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := C i) (Nat.le_of_not_gt hn)
  let g : Embedding (F i) Q := {
    toFun := t ∘ e
    injective := hi.comp e.injective
    map_tuple := by
      intro s hs
      exact ht ⟨e ∘ s,e.injective.comp (hF s hs)⟩ }
  obtain ⟨v,hv⟩ := P.data_free i g
  exact hv (mem_filter.mp (he ⟨v,rfl⟩)).2

section Products

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {κ : Type w} {C : κ → Type z} {F : ∀ i, Palette 3 (C i)} {q T h : ℕ}

theorem JoinPartition.data_mass_mul_le_of_complete_marginals
    (G : ∀ i, Palette 3 (X i)) (P : JoinPartition F (pi G) (Fin q))
    {j : κ} [Fintype (C j)] (hF : (F j).Rainbow) (hcard : Fintype.card (C j) ≤ h)
    {ν : ∀ i, (Fin T → X i) → ℝ} {μ : ∀ i, X i → ℝ}
    (hν : ∀ i, IsProbabilityWeight (ν i))
    (hcomplete : ∀ i t, ν i t ≠ 0 → Function.Injective t ∧ IsCompleteTuple (G i) t)
    (hmarg : ∀ i a x, (∑ t, if t a = x then ν i t else 0) = μ i x) :
    (T : ℝ)*mass (piWeight μ) (univ.filter (fun x => P.color x = none)) ≤ (h : ℝ)-1 := by
  classical
  apply aligned_mass_mul_le_of_count_le hν hmarg
  intro ξ hξ
  have hc (i : ι) := hcomplete i (ξ i) ((Finset.prod_ne_zero_iff.mp hξ) i (mem_univ i))
  let i₀ : ι := Classical.choice inferInstance
  have hinj : Function.Injective (alignedPoint ξ) := by
    intro a b hab
    exact (hc i₀).1 (congrArg (fun x => x i₀) hab)
  have ht := isCompleteTuple_alignedPoint G (fun i => (hc i).2)
  have hpos := P.card_data_positions_lt hF ht hinj
  have he : alignedPositions (univ.filter (fun x => P.color x = none)) ξ =
      univ.filter (fun a : Fin T => P.color (alignedPoint ξ a) = none) := by
    ext a
    simp only [mem_alignedPositions,mem_filter,mem_univ,true_and]
  rw [he]
  have hcount : (univ.filter (fun a : Fin T => P.color (alignedPoint ξ a) = none)).card+1 ≤ h :=
    Nat.succ_le_of_lt (hpos.trans_le hcard)
  have hcountR : ((univ.filter (fun a : Fin T => P.color (alignedPoint ξ a) = none)).card : ℝ)+1 ≤ h := by
    exact_mod_cast hcount
  linarith only [hcountR]

end Products
end SingletonTransfer.Palette
