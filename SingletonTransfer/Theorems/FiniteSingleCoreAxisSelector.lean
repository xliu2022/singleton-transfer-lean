module

public import SingletonTransfer.Theorems.SingleCoreAxisSelector
public import SingletonTransfer.Hypergraph.FiniteManuscriptRootConcentration
public import SingletonTransfer.Palette.SingleCoreAxisCompiler

/-!
# The product selector for every manuscript-admissible finite order

The sharp `(m-1) ε` anchored joint moment is used in both actual
root-section exclusions. The final theorem assumes exactly the finite
order conditions printed in the manuscript and adds no asymptotic cutoff.
The type space remains the exact zero/one-core space.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {m : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.root_sections_forbid_tuple_exact (hχ : Admissible P F χ)
    {r ε : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (j : I) (l : R) (t : Fin (m + 2) → B j ⊕ A j)
    (hb : 0 < rootMass χ j l (t 0)) (hc : 0 < rootMass χ j l (t 1))
    (hcross : 36 * r ^ 2 < rootMass χ j l (t 0) * rootMass χ j l (t 1))
    (hbudget : ((m - 1 : ℕ) : ℝ) * ε + 4 * ε ^ 2 / rootMass χ j l (t 0) +
      4 * ε ^ 2 / rootMass χ j l (t 1) < ∏ a : Fin m, rootMass χ j l (t a.succ.succ))
    (p₀ : FacePalette.Profile (C j)) :
    KGraph.tupleEdge t ∉ ((P j).profileGraph p₀).edges := by
  intro ht
  obtain ⟨a, ha, x, y, hx, hy, hxy⟩ := KGraph.exists_anchored_cross_edge_exact
    (fun i : {i : I // i ≠ j} => (P i.val).aux.support)
    hr hr3 hε (fun i => hP i.val) (fun i => hm i.val) (fun d hd i =>
      (exactError_le_error d (lt_of_le_of_lt hd (hm i.val))).trans (herr d hd i.val))
    (fun a : Fin m => rootSection χ j l (t a.succ.succ))
    (rootSection χ j l (t 0)) (rootSection χ j l (t 1)) hb hc hcross hbudget
  apply hχ.no_root_section_edge j l p₀ t ht (KGraph.anchoredCompletion a x y)
  · intro d
    cases d using Fin.cases with
    | zero => exact hx
    | succ d =>
      cases d using Fin.cases with
      | zero => exact hy
      | succ d => exact ha d
  · intro i
    simp only [KGraph.anchoredCompletion_coordinate, KGraph.tupleEdge_cons]
    exact hxy i

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {m : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.root_sections_forbid_of_bounds_exact (hχ : Admissible P F χ)
    {r ε a b c : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (hcross : 36 * r ^ 2 < b * c)
    (hbudget : ((m - 1 : ℕ) : ℝ) * ε + 4 * ε ^ 2 / b + 4 * ε ^ 2 / c < a ^ m)
    (j : I) (l : R) (t : Fin (m + 2) → B j ⊕ A j)
    (hfirst : b ≤ rootMass χ j l (t 0)) (hsecond : c ≤ rootMass χ j l (t 1))
    (hrest : ∀ d : Fin m, a ≤ rootMass χ j l (t d.succ.succ))
    (p₀ : FacePalette.Profile (C j)) :
    KGraph.tupleEdge t ∉ ((P j).profileGraph p₀).edges := by
  apply hχ.root_sections_forbid_tuple_exact hr hr3 hε hP hm herr j l t
    (hb.trans_le hfirst) (hc.trans_le hsecond) ?_ ?_ p₀
  · exact hcross.trans_le (mul_le_mul hfirst hsecond hc.le (hb.le.trans hfirst))
  · have hprod : a ^ m ≤ ∏ d : Fin m, rootMass χ j l (t d.succ.succ) := by
      calc
        _ = ∏ _d : Fin m, a := by simp only [prod_const, card_univ, Fintype.card_fin]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => ha) (fun d _ => hrest d)
    have hleft := div_le_div_of_nonneg_left (show 0 ≤ 4 * ε ^ 2 by positivity) hb hfirst
    have hright := div_le_div_of_nonneg_left (show 0 ≤ 4 * ε ^ 2 by positivity) hc hsecond
    linarith only [hbudget, hprod, hleft, hright]

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {m : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.common_candidate_labels_card_le_one_exact (hχ : Admissible P F χ)
    {r ε ell : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (hell : 0 < ell) (hcross : 36 * r ^ 2 < ell * (3 / 4))
    (hbudget : ((m - 1 : ℕ) : ℝ) * ε + 4 * ε ^ 2 / ell + 4 * ε ^ 2 / (3 / 4) < ell ^ m)
    (j : I) (L : Finset R) (D : R → Finset (A j))
    (hD : ∀ l ∈ L, 9 * r / 10 < mass (uniformWeight (A j)) (D l))
    (hhigh : ∀ l ∈ L, ∀ a ∈ D l, 3 / 4 ≤ rootMass χ j l (Sum.inr a))
    (hdisj : ∀ l l', l ≠ l' → Disjoint (D l) (D l'))
    (U : Face (m + 1) (B j))
    (hlink : (1 - r) * Fintype.card (A j) ≤ ((P j).links U).card) :
    (commonLabels (regularCandidates χ j L ell) U.val).card ≤ 1 := by
  classical
  let u := KGraph.enumerate U.val U.property
  have hu : KGraph.tupleEdge u = U.val := KGraph.tupleEdge_enumerate U.val U.property
  have humem (d : Fin (m + 1)) : u d ∈ U.val :=
    hu ▸ KGraph.mem_tupleEdge.mpr ⟨d, rfl⟩
  let K := commonLabels (regularCandidates χ j L ell) U.val
  have hL (l : R) (hl : l ∈ K) : l ∈ L :=
    (mem_filter.mp ((mem_filter.mp hl).2 (u 0) (humem 0))).1
  have hcore (l : R) (hl : l ∈ K) (d : Fin (m + 1)) :
      ell < rootMass χ j l (Sum.inl (u d)) :=
    (mem_filter.mp ((mem_filter.mp hl).2 (u d) (humem d))).2
  have hmiss (l : R) (hl : l ∈ K) : D l ⊆ ((P j).links U)ᶜ := by
    intro a ha
    apply mem_compl.mpr
    intro haU
    let p₀ : FacePalette.Profile (C j) := fun J => Classical.choice inferInstance
    have ht : KGraph.tupleEdge (CoreFacePalette.mixedTuple u a) ∈ ((P j).profileGraph p₀).edges := by
      rw [CoreFacePalette.tupleEdge_mixedTuple, hu]
      exact (P j).mixed_edge p₀ U haU
    exact hχ.root_sections_forbid_of_bounds_exact hr hr3 hε hP hm herr hell.le hell
      (by norm_num : (0 : ℝ) < 3 / 4) hcross hbudget j l
      (CoreFacePalette.mixedTuple u a)
      (by simpa only [CoreFacePalette.mixedTuple_zero] using (hcore l hl 0).le)
      (by simpa only [CoreFacePalette.mixedTuple_one] using hhigh l (hL l hl) a ha)
      (fun d => by simpa only [CoreFacePalette.mixedTuple_succ_succ] using (hcore l hl d.succ).le)
      p₀ ht
  have hmissing : mass (uniformWeight (A j)) ((P j).links U)ᶜ ≤ r := by
    rw [mass_compl_eq_one_sub isProbabilityWeight_uniformWeight]
    have hmassing : mass (uniformWeight (A j)) ((P j).links U) =
        (((P j).links U).card : ℝ) / (Fintype.card (A j) : ℝ) := by
      simp only [mass, uniformWeight, sum_const, nsmul_eq_mul, mul_one_div]
    rw [hmassing]
    have hd := (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hlink
    linarith only [hd]
  apply card_le_one.mpr
  intro l hl l' hl'
  by_contra hne
  have hsub : D l ∪ D l' ⊆ ((P j).links U)ᶜ := union_subset (hmiss l hl) (hmiss l' hl')
  have hb := (mass_mono isProbabilityWeight_uniformWeight.1 hsub).trans hmissing
  have he : mass (uniformWeight (A j)) (D l ∪ D l') =
      mass (uniformWeight (A j)) (D l) + mass (uniformWeight (A j)) (D l') :=
    sum_union (hdisj l l' hne)
  rw [he] at hb
  linarith only [hb, hD l (hL l hl), hD l' (hL l' hl'), hr]

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {m T : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.exists_core_partition_of_few_candidates_exact (hχ : Admissible P F χ)
    {r ε s ell δ : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (hs : 0 < s) (hell : 0 ≤ ell) (hcross : 36 * r ^ 2 < s * s)
    (hbudget : ((m - 1 : ℕ) : ℝ) * ε + 4 * ε ^ 2 / s + 4 * ε ^ 2 / s < s ^ m)
    (j : I) (L : Finset R)
    {W : Type*} [DecidableEq W] (Q : KGraph (m + 2) W)
    (f : KGraph.Embedding Q (P j).core)
    (hfew : ∀ v, (L.filter (fun l => ell < rootMass χ j l (Sum.inl (f v)))).card ≤ 1)
    (hsum : ((Lᶜ).card : ℝ) * s + s + (Fintype.card R : ℝ) * ell ≤ δ)
    {ν : ∀ i, (Fin T → A i) → ℝ}
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (hsupp : ∀ i t, ν i t ≠ 0 → t ∈ (P i).aux.cliqueTuples T)
    (hmarg : ∀ i d x, (∑ t, if t d = x then ν i t else 0) = uniformWeight (A i) x)
    (hT : ∀ a, Fintype.card (V a) ≤ T)
    (hδ : ∀ a, (Fintype.card (V a) : ℝ) * δ < 1) :
    Nonempty (KGraph.JoinPartition F Q R) := by
  classical
  let color (v : W) := thresholdRootLabel (fun l => rootMass χ j l (Sum.inl (f v))) s
  refine ⟨⟨color, ?_, ?_⟩⟩
  · intro l E hE hcolor
    let u := KGraph.enumerate E (Q.uniform E hE)
    have hu : KGraph.tupleEdge u = E := KGraph.tupleEdge_enumerate E (Q.uniform E hE)
    have hmass (d : Fin (m + 2)) : s ≤ rootMass χ j l (Sum.inl (f (u d))) := by
      have humem : u d ∈ E := hu ▸ KGraph.mem_tupleEdge.mpr ⟨d, rfl⟩
      exact (thresholdRootLabel_some (hcolor (u d) humem)).le
    let p₀ : FacePalette.Profile (C j) := fun J => Classical.choice inferInstance
    have hedge : KGraph.tupleEdge (fun d => Sum.inl (f (u d))) ∈ ((P j).profileGraph p₀).edges := by
      have he := ((P j).coreEmbedding p₀).map_edge _ (f.map_edge E hE)
      change (E.image f).image Sum.inl ∈ ((P j).profileGraph p₀).edges at he
      simpa only [← hu, KGraph.tupleEdge, image_image, Function.comp_def] using he
    exact hχ.root_sections_forbid_of_bounds_exact hr hr3 hε hP hm herr hs.le hs hs
      hcross hbudget j l (fun d => Sum.inl (f (u d))) (hmass 0) (hmass 1)
      (fun d => hmass d.succ.succ) p₀ hedge
  · intro a g
    by_contra! hn
    apply hχ.not_all_core_root_sums_small j a (f.comp g) hν hsupp hmarg (hT a) (hδ a)
    intro v
    apply (sum_le_of_one_large_regular_label
      (fun l => rootMass χ j l (Sum.inl (f (g v)))) L hs.le hell ?_ (hfew (g v))).trans hsum
    intro l
    exact thresholdRootLabel_none (hn v) l

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

variable {W : Type*} [Fintype W] [DecidableEq W]

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {m : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.exists_selected_core_with_few_candidates_exact (hχ : Admissible P F χ)
    {r ε ell : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (hell : 0 < ell) (hcross : 36 * r ^ 2 < ell * (3 / 4))
    (hbudget : ((m - 1 : ℕ) : ℝ) * ε + 4 * ε ^ 2 / ell + 4 * ε ^ 2 / (3 / 4) < ell ^ m)
    (j : I) (L : Finset R) (D : R → Finset (A j))
    (hD : ∀ l ∈ L, 9 * r / 10 < mass (uniformWeight (A j)) (D l))
    (hhigh : ∀ l ∈ L, ∀ a ∈ D l, 3 / 4 ≤ rootMass χ j l (Sum.inr a))
    (hdisj : ∀ l l', l ≠ l' → Disjoint (D l) (D l'))
    (hs : 2 ≤ m + 1) (hc : 1 ≤ (Fintype.card R).choose 2)
    (Q : KGraph (m + 2) W)
    (core : KGraph.Embedding
      (Q.blowup (LinearChromatic.witnessOrder (m + 1) ((Fintype.card R).choose 2))) (P j).core)
    (hlinks : ∀ v E (hE : E ∈
        (LinearChromatic.effectiveGraph (m + 1) ((Fintype.card R).choose 2) hs hc).edges),
      (1 - r) * Fintype.card (A j) ≤ ((P j).links
        (Face.map (coreCloneMap core v) ⟨E,
          (LinearChromatic.effectiveGraph (m + 1) ((Fintype.card R).choose 2) hs hc).uniform E hE⟩)).card) :
    ∃ f : KGraph.Embedding Q (P j).core,
      ∀ v, (regularCandidates χ j L ell (f v)).card ≤ 1 := by
  classical
  have hselect (v : W) : ∃ c, (regularCandidates χ j L ell (core (v, c))).card ≤ 1 := by
    apply exists_one_label_linearChromatic (m + 1) hs hc
      (fun c => regularCandidates χ j L ell (core (v, c)))
    intro E hE
    let U : Face (m + 1) (B j) := Face.map (coreCloneMap core v) ⟨E,
      (LinearChromatic.effectiveGraph (m + 1) ((Fintype.card R).choose 2) hs hc).uniform E hE⟩
    have hbound := hχ.common_candidate_labels_card_le_one_exact hr hr3 hε hP hm herr
      hell hcross hbudget j L D hD hhigh hdisj U (hlinks v E hE)
    have he : commonLabels (fun c => regularCandidates χ j L ell (core (v, c))) E =
        commonLabels (regularCandidates χ j L ell) U.val := by
      ext l
      simp only [commonLabels, mem_filter, mem_univ, true_and, U, Face.map_val,
        mem_map, forall_exists_index, and_imp]
      constructor
      · intro h b c hc hcb
        subst b
        exact h c hc
      · intro h c hc
        exact h _ c hc rfl
    rw [he]
    exact hbound
  choose c hc using hselect
  exact ⟨selectedCoreEmbedding core c, hc⟩

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {m T h : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.exists_core_partition_of_regular_coordinate_exact (hχ : Admissible P F χ)
    (q : ℕ) (hqcard : Fintype.card R = q)
    {r ε B₁ : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (hmixed : ((m - 1 : ℕ) : ℝ) * ε + 4 * ε ^ 2 / (128 * r ^ 2) +
      4 * ε ^ 2 / (3 / 4) < (128 * r ^ 2) ^ m)
    (hroot : ((m - 1 : ℕ) : ℝ) * ε + 4 * ε ^ 2 / (8 * r) + 4 * ε ^ 2 / (8 * r) < (8 * r) ^ m)
    (hqr : (q : ℝ) * r < 1)
    (j : I) (L : Finset R) (D : R → Finset (A j))
    (hD : ∀ l ∈ L, 9 * r / 10 < mass (uniformWeight (A j)) (D l))
    (hhigh : ∀ l ∈ L, ∀ a ∈ D l, 3 / 4 ≤ rootMass χ j l (Sum.inr a))
    (hdisj : ∀ l l', l ≠ l' → Disjoint (D l) (D l'))
    (hexc : ((Lᶜ).card : ℝ) * r < B₁)
    (hs : 2 ≤ m + 1) (hc : 1 ≤ q.choose 2)
    {ν : ∀ i, (Fin T → A i) → ℝ}
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (hsupp : ∀ i t, ν i t ≠ 0 → t ∈ (P i).aux.cliqueTuples T)
    (hmarg : ∀ i d x, (∑ t, if t d = x then ν i t else 0) = uniformWeight (A i) x)
    (horder : ∀ a, Fintype.card (V a) ≤ h) (hT : h ≤ T)
    (hsmall : (h : ℝ) * (8 * B₁ + 136 * r) < 1)
    {W : Type*} [Fintype W] [DecidableEq W] (Q : KGraph (m + 2) W)
    (core : KGraph.Embedding
      (Q.blowup (LinearChromatic.witnessOrder (m + 1) (q.choose 2))) (P j).core)
    (hlinks : ∀ v E (hE : E ∈
        (LinearChromatic.effectiveGraph (m + 1) (q.choose 2) hs hc).edges),
      (1 - r) * Fintype.card (A j) ≤ ((P j).links
        (Face.map (coreCloneMap core v) ⟨E,
          (LinearChromatic.effectiveGraph (m + 1) (q.choose 2) hs hc).uniform E hE⟩)).card) :
    Nonempty (KGraph.JoinPartition F Q R) := by
  subst q
  have hsq : 0 < r ^ 2 := sq_pos_of_pos hr
  obtain ⟨f, hfew⟩ := hχ.exists_selected_core_with_few_candidates_exact hr hr3 hε hP hm herr
    (by positivity : 0 < 128 * r ^ 2) (by nlinarith only [hsq]) hmixed
    j L D hD hhigh hdisj hs hc Q core hlinks
  have hBpos : 0 < B₁ := (show 0 ≤ ((Lᶜ).card : ℝ) * r by positivity).trans_lt hexc
  have hsum : ((Lᶜ).card : ℝ) * (8 * r) + 8 * r +
      (Fintype.card R : ℝ) * (128 * r ^ 2) ≤ 8 * B₁ + 136 * r := by
    have hmul := mul_le_mul_of_nonneg_right hqr.le hr.le
    have hex := mul_lt_mul_of_pos_left hexc (by norm_num : (0 : ℝ) < 8)
    nlinarith only [hmul, hex]
  apply hχ.exists_core_partition_of_few_candidates_exact hr hr3 hε hP hm herr
    (by positivity : 0 < 8 * r) (by positivity : 0 ≤ 128 * r ^ 2)
    (by nlinarith only [hsq]) hroot j L Q f hfew hsum hν hsupp hmarg
    (fun a => (horder a).trans hT)
  intro a
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (horder a))
    (show 0 ≤ 8 * B₁ + 136 * r by positivity)
  exact hh.trans_lt hsmall

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel Palette KGraph
open scoped BigOperators

universe u v w z y

/-- Proposition 4.20 at every common order satisfying the displayed finite
conditions. The coloring is only defined on zero/one-core axis types. -/
theorem higher_face_product_selector_finite (m q h : ℕ)
    (hkh : m + 3 ≤ h) (hq : generalFaceSelectorBound (m + 3) h ≤ q)
    (X : Type u) [Fintype X] [DecidableEq X]
    (H : ManuscriptRootOrderConditions m (Fintype.card X) (directedGuardDeficit q))
    (t : ℕ) [Nonempty (Fin t)] [Nontrivial (Fin t)]
    (B : Fin t → Type v) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (C : ∀ i : Fin t, ProperFace (m + 3) X → Type w) [∀ i J, Nonempty (C i J)]
    (P : ∀ i, CoreFacePalette (m + 2) (B i) X (C i))
    (κ : Type z) (V : κ → Type y) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (F : ∀ a, KGraph (m + 3) (V a)) (a₀ : κ)
    (W : Fin t → Type*) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (Q : ∀ i, KGraph (m + 3) (W i))
    (core : ∀ i, KGraph.Embedding
      ((Q i).blowup (LinearChromatic.witnessOrder (m + 2) (q.choose 2))) (P i).core)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree
      ((1 - directedGuardDeficit q) * Fintype.card X))
    (hclique : ∀ i, (P i).aux.UniformCliqueMarginals (shadowSelectorLength h))
    (horder : ∀ a, Fintype.card (V a) ≤ h)
    (hlinks : ∀ i v E (hE : E ∈
        (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega)
          (general_face_selector_scalars (by omega) hkh hq).2.2.2.2).edges),
      (1 - directedGuardDeficit q) * Fintype.card X ≤ ((P i).links
        (Face.map (coreCloneMap (core i) v) ⟨E,
          (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega)
            (general_face_selector_scalars (by omega) hkh hq).2.2.2.2).uniform E hE⟩)).card)
    (χ : TypeSpace B (fun _ => X) → Option (Fin q)) (hχ : Admissible P F χ) :
    ∃ j, Nonempty (KGraph.JoinPartition F (Q j) (Fin q)) := by
  classical
  obtain ⟨S, _, _, _, hc⟩ := general_face_selector_scalars (by omega) hkh hq
  let r := directedGuardDeficit q
  let ε := manuscriptRootNu m (Fintype.card X)
  have hr : 0 < r := S.deficit_pos
  have hr3 : r ≤ 1 / 3 := by have := S.deficit_small; change r < 1 / 8388608 at this; linarith
  have hε : 0 ≤ ε := manuscriptRootNu_nonneg _ _
  have hnlarge := H.order
  have hm : m + 1 < Fintype.card X := by omega
  let instX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have herr : ∀ d ≤ m + 1, error (Fin d) X ≤ ε := H.injection_error rfl
  have hmixed : (((m + 1) - 1 : ℕ) : ℝ) * ε + 4 * ε ^ 2 / (128 * r ^ 2) +
      4 * ε ^ 2 / (3 / 4) < (128 * r ^ 2) ^ (m + 1) := by
    calc
      _ = (m : ℝ) * ε + 4 * ε ^ 2 * (1 / (128 * r ^ 2) + 4 / 3) := by
        simp only [Nat.add_sub_cancel]
        ring
      _ < _ := H.medium
  have hroot : (((m + 1) - 1 : ℕ) : ℝ) * ε + 4 * ε ^ 2 / (8 * r) +
      4 * ε ^ 2 / (8 * r) < (8 * r) ^ (m + 1) := by
    calc
      _ = (m : ℝ) * ε + ε ^ 2 / r := by
        simp only [Nat.add_sub_cancel]
        ring
      _ < _ := H.root_colours
  choose ν hν hsupp hmarg using hclique
  have hTpos : 0 < shadowSelectorLength h := by have := S.length_three; omega
  have hmass : mass (piWeight (fun _ : Fin t => uniformWeight X))
      (RootPartition.data (auxColor χ)) ≤ manuscriptRootEta h := by
    have hh := hχ.aux_data_mass_mul_le a₀ hν hsupp hmarg
    have horder' : (Fintype.card (V a₀) : ℝ) ≤ h := Nat.cast_le.mpr (horder a₀)
    apply (le_div_iff₀ (Nat.cast_pos.mpr hTpos)).mpr
    linarith only [hh, horder']
  obtain ⟨j, L, hexc, hlarge, hdisj⟩ := manuscript_root_concentration_finite m q h hkh hq
    X t H (fun i => (P i).aux.support) (auxColor χ) hP hχ.aux_root_independent hmass
  have hhigh : ∀ l ∈ L, ∀ a ∈ RootPartition.largeSection (auxColor χ) (uniformWeight X) j l,
      3 / 4 ≤ rootMass χ j l (Sum.inr a) := by
    intro l _ a ha
    rw [rootMass_aux]
    exact (mem_filter.mp ha).2
  have hq100 : (100 : ℝ) ≤ q := by
    have hh := (generalFaceSelector_q_bounds (by omega : 3 ≤ m + 3) hkh hq).1
    exact (by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ 40).trans hh
  have hqerror : r ^ 2 ≤ (q : ℝ) * directedClosureError q := by
    have hh := mul_le_mul_of_nonneg_right hq100 (sq_nonneg r)
    change r ^ 2 ≤ (q : ℝ) * (r ^ 2 / 100)
    nlinarith only [hh]
  have hη : manuscriptRootEta h ≤ shadowSelectorEta h := S.data_mass
  have hsmall : (h : ℝ) * (8 * (104 * manuscriptRootEta h + 2 * r ^ 2) + 136 * r) < 1 := by
    have hb : 8 * (104 * manuscriptRootEta h + 2 * r ^ 2) + 136 * r ≤
        8 * (104 * shadowSelectorEta h + 2 * (q : ℝ) * directedClosureError q) + 136 * r := by
      linarith only [hη, hqerror]
    exact ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg h)).trans_lt S.data_lift).trans
      (by norm_num)
  have hselect := hχ.exists_core_partition_of_regular_coordinate_exact q (Fintype.card_fin q)
    hr hr3 hε hP (fun _ => hm) (fun d hd _ => herr d hd) hmixed hroot S.root_capacity
    j L (RootPartition.largeSection (auxColor χ) (uniformWeight X) j)
    hlarge hhigh hdisj hexc (by omega) hc hν hsupp hmarg horder
    (by have := S.length_twice; omega) hsmall (Q j)
  exact ⟨j, hselect (core j) (hlinks j)⟩

end SingletonTransfer.SingleCoreAxis
