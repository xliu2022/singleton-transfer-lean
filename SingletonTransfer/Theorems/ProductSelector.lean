module

public import SingletonTransfer.Theorems.CompatibilityKernel
public import SingletonTransfer.Theorems.ExactCliqueMarginals
public import SingletonTransfer.Weighted.SelectorParameters
public import SingletonTransfer.Theorems.WeightedSelector

/-!
# From a homomorphism of product palettes to a root-class factor

The explicit manuscript bound on `q` supplies every scalar estimate. Optimal
weights supply both the actual compatibility kernels and the exact clique
marginals on their positive supports; the weighted selector then concludes
on the complete color set of one source factor.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

attribute [local instance] Classical.propDecidable

universe u v w x y z

private theorem exists_selector_factor_data
    {k h q : ℕ} {V : Type v} {U : Type w} [Fintype V]
    {P : Palette k V} {E : Palette k U} (f : Hom P E)
    (hP : P.Rainbow) (hk : 3 ≤ k) (hh : k ≤ h)
    (hq : SelectorParameters.Q k h ≤ q)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (hopt : weightedValue P μ = lagrangian P)
    (hdensity : MomentBounds.threshold k (q : ℝ) < lagrangian P) :
    ∃ K : weightSupport μ → weightSupport μ → ℝ,
      ∃ ν : (Fin (SelectorParameters.t k h) → weightSupport μ) → ℝ,
      (∀ x y, 0 ≤ K x y) ∧
      Supported (fun x y => Compatible E (f x.val) (f y.val)) K ∧
      DoublyStochastic (fun x => μ x.val) K ∧
      MeanZeroBound (fun x => μ x.val) K (SelectorParameters.rho k q) ∧
      IsProbabilityWeight ν ∧
      (∀ a, ν a ≠ 0 → IsCompleteTuple (P.induce (weightSupport μ)) a) ∧
      ∀ i x, (∑ a, if a i = x then ν a else 0) = μ x.val := by
  classical
  obtain ⟨K, hK, hsupport, hDS, hmean, _hsym⟩ :=
    exists_compatibilityKernel_on_support f hμ hopt
      (SelectorParameters.eps_pos hk hq) (SelectorParameters.eps_le_third hk hq)
      (SelectorParameters.kernel_deficit_le hk hq hdensity)
  have hvalue := lagrangian_induce_weightSupport P hμ hopt
  have hopt' : weightedValue (P.induce (weightSupport μ)) (fun x => μ x.val) =
      lagrangian (P.induce (weightSupport μ)) := by
    rw [weightedValue_induce_weightSupport P hμ.1, hopt, hvalue]
  have hsmall : (k.factorial : ℝ) * (SelectorParameters.t k h : ℝ) *
      ((SelectorParameters.t k h).choose k : ℝ) *
      (1 - lagrangian (P.induce (weightSupport μ))) < 1 := by
    rw [hvalue]
    exact SelectorParameters.clique_failure_lt_one hk hh hq hdensity
  obtain ⟨ν, hν, hcomplete, hmarg⟩ :=
    exists_exact_clique_marginals_of_optimal (P.induce (weightSupport μ))
      (hP.induce _) (by omega) (SelectorParameters.k_le_t hh) hμ.restrictSupport
      hopt' hsmall
  refine ⟨K, ν, hK, hsupport, hDS, ?_, hν, ?_, ?_⟩
  · simpa only [SelectorParameters.three_mul_eps] using hmean
  · exact fun a ha => (hcomplete a ha).2
  · intro i x
    exact (Finset.sum_congr rfl
      (fun a _ => (ite_eq_ite (a i = x) (ν a) 0).mpr trivial)).trans (hmarg i x)

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {V : ι → Type v} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {U : ι → Type w} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {W : Type x} [Fintype W] [DecidableEq W]
  {α : Type y} [Nonempty α] {C : α → Type z} [∀ b, Fintype (C b)]
  {k h q : ℕ}

/-- The manuscript's product lemma with its explicit `Q(k,h)` and no
auxiliary analytic premises. Pair coverage is taken in each ambient palette;
the conclusion retains every source color, including colors of zero optimal
weight. No nonemptiness assumption on the factor index is needed. -/
theorem exists_rootClass_factor_of_product_hom
    (P : ∀ i, Palette k (V i)) (E : ∀ i, Palette k (U i))
    {T : Palette k W} {A : ∀ b, Palette k (C b)}
    (f : ∀ i, Hom (P i) (E i)) (φ : Hom (pi E) T)
    (hk : 3 ≤ k) (hh : k ≤ h) (hq : SelectorParameters.Q k h ≤ q)
    (hP : ∀ i, (P i).Rainbow)
    (hdensity : ∀ i, MomentBounds.threshold k (q : ℝ) < lagrangian (P i))
    (hpair : ∀ i, CoversPairs (E i) (f i))
    (hA : ∀ b, (A b).Rainbow) (hsize : ∀ b, Fintype.card (C b) ≤ h)
    (hT : RootClass A q T) : ∃ j, RootClass A q (P j) := by
  classical
  have hnonempty (i : ι) : Nonempty (V i) := by
    by_contra hn
    have : IsEmpty (V i) := not_nonempty_iff.mp hn
    have hd := hdensity i
    rw [lagrangian_of_isEmpty] at hd
    exact not_lt_of_ge (SelectorParameters.threshold_nonneg hk hq) hd
  have hweights (i : ι) :
      ∃ μ : V i → ℝ, IsProbabilityWeight μ ∧ weightedValue (P i) μ = lagrangian (P i) := by
    have := hnonempty i
    exact exists_weightedValue_eq_lagrangian (P i)
  choose μ hμ hopt using hweights
  let X : ι → Type v := fun i => weightSupport (μ i)
  let H : ∀ i, Palette k (X i) := fun i => (P i).induce (weightSupport (μ i))
  let g : ∀ i, Hom (H i) (P i) := fun i => induceHom (P i) (weightSupport (μ i))
  let μ' : ∀ i, X i → ℝ := fun i x => μ i x.val
  have hg (i : ι) : Function.Injective (g i) := fun _ _ hxy => Subtype.ext hxy
  have hH (i : ι) : (H i).Rainbow := (hP i).induce _
  have hμ' (i : ι) : IsProbabilityWeight (μ' i) := (hμ i).restrictSupport
  have hvalue (i : ι) : lagrangian (H i) = lagrangian (P i) :=
    lagrangian_induce_weightSupport (P i) (hμ i) (hopt i)
  have hopt' (i : ι) : weightedValue (H i) (μ' i) = lagrangian (H i) := by
    calc
      _ = weightedValue (P i) (μ i) := weightedValue_induce_weightSupport (P i) (hμ i).1
      _ = lagrangian (P i) := hopt i
      _ = lagrangian (H i) := (hvalue i).symm
  have hdensity' (i : ι) : MomentBounds.threshold k (q : ℝ) < lagrangian (H i) := by
    rw [hvalue]
    exact hdensity i
  have hinputs (i : ι) : ∃ K : X i → X i → ℝ,
      ∃ ν : (Fin (SelectorParameters.t k h) → X i) → ℝ,
      (∀ x y, 0 ≤ K x y) ∧
      Supported (fun x y => Compatible (E i) (f i (g i x)) (f i (g i y))) K ∧
      DoublyStochastic (μ' i) K ∧
      MeanZeroBound (μ' i) K (SelectorParameters.rho k q) ∧
      IsProbabilityWeight ν ∧
      (∀ a, ν a ≠ 0 → IsCompleteTuple (H i) a) ∧
      ∀ a x, (∑ b, if b a = x then ν b else 0) = μ' i x := by
    obtain ⟨K, ν, hK, hsupport, hDS, hmean, hν, hcomplete, hmarg⟩ :=
      exists_selector_factor_data (f i) (hP i) hk hh hq (hμ i) (hopt i) (hdensity i)
    refine ⟨K, ν, hK, hsupport, hDS, hmean, hν, hcomplete, ?_⟩
    intro a x
    exact (Finset.sum_congr rfl
      (fun b _ => (ite_eq_ite (b a = x) (ν b) 0).mpr trivial)).trans (hmarg a x)
  choose K ν hKpos hsupport hK hmean hν hcomplete hmarg using hinputs
  obtain ⟨R, hcard, hR, hdef⟩ := hT
  exact exists_rootClass_factor_of_weighted_data
    (n := SelectorParameters.t k h) (ρ := SelectorParameters.rho k q)
    (η := SelectorParameters.eta k) (M := SelectorParameters.m0 k)
    H P E g hg f φ hH hP hpair hk hh hA hsize
    (SelectorParameters.bounds hq).pair (SelectorParameters.bounds hq).correction
    hμ' hopt' hdensity' hK hKpos hsupport hmean (SelectorParameters.rho_pos hk hq)
    hν hcomplete hmarg (SelectorParameters.two_mul_h_le_t k h)
    (SelectorParameters.eta_pos k) (SelectorParameters.m0_pos hk)
    (SelectorParameters.outside_mass_lt_eta hk hh) (SelectorParameters.heavy_condition hk hq)
    (fun _ hr => SelectorParameters.heavy_section_lower hk hq hr)
    (SelectorParameters.q_mul_error_le_eta hk hq) (SelectorParameters.three_eta_lt_budget k)
    (SelectorParameters.eta_mul_q_rho_le hk hq) hR hcard hdef

end SingletonTransfer.Palette
