module

public import SingletonTransfer.Structure.PairCoveredTemplateAnchors
public import SingletonTransfer.Structure.TemplateLocalSampling
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Actual finite partition recovery near a pair-covered template

The recovery loss is the real labelled edit distance to a clone of the
supporting graph. Its witness-weighted expectation is one fixed local graph
test, hence converges under hom-density convergence. The limiting test is
identically zero on the template. Finite averaging selects actual partitions
whose edit errors tend to zero; no partition or recovery premise is assumed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.PairCoveredTemplate

open KGraph Palette WeightedKernel Filter TemplateSampling
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

universe u v
variable {k m N : ℕ} {V : Type u} {U : Type v}
  [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

theorem tupleEdge_clone_iff (G : KGraph k V) (f : U → V) (t : Fin k → U) :
    tupleEdge t ∈ (G.clone f).edges ↔ tupleEdge (f ∘ t) ∈ G.edges := by
  rw [← mem_toPalette, toPalette_clone, Palette.mem_clone, mem_toPalette]

omit [Fintype U] [DecidableEq U] in
def tupleError (P : KGraph k (Fin m)) (i₀ : Fin m) (G : KGraph k V)
    (a : Fin m → V) (t : Fin k → V) : ℝ :=
  ((if tupleEdge t ∈ G.edges then (1 : ℝ) else 0) -
    (if tupleEdge (label P i₀ G a ∘ t) ∈ P.edges then 1 else 0)) ^ 2

theorem tupleError_clone (P : KGraph k (Fin m)) (i₀ : Fin m)
    (G : KGraph k V) (f : U → V) (a : Fin m → U) (t : Fin k → U) :
    tupleError P i₀ (G.clone f) a t = tupleError P i₀ G (f ∘ a) (f ∘ t) := by
  unfold tupleError
  simp only [tupleEdge_clone_iff]
  have hl : label P i₀ (G.clone f) a ∘ t = label P i₀ G (f ∘ a) ∘ (f ∘ t) := by
    funext i
    exact label_clone P i₀ G f a (t i)
  rw [hl]

omit [Fintype U] [DecidableEq U] in
theorem tupleError_eq_disagreement (P : KGraph k (Fin m)) (i₀ : Fin m)
    (G : KGraph k V) (a : Fin m → V) (t : Fin k → V) :
    tupleError P i₀ G a t =
      ((if tupleEdge t ∈ G.edges then (1 : ℝ) else 0) -
        (if tupleEdge t ∈ (P.clone (label P i₀ G a)).edges then 1 else 0)) ^ 2 := by
  simp only [tupleEdge_clone_iff]
  rfl

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
def localEditTest (P : KGraph k (Fin m)) (i₀ : Fin m)
    (Q : KGraph k (Fin m ⊕ Fin k)) : ℝ :=
  if Witness P Q Sum.inl then tupleError P i₀ Q Sum.inl Sum.inr else 0

omit [Fintype U] [DecidableEq U] in
theorem localEditTest_clone (P : KGraph k (Fin m)) (i₀ : Fin m)
    (G : KGraph k V) (f : Fin m ⊕ Fin k → V) :
    localEditTest P i₀ (G.clone f) =
      if Witness P G (f ∘ Sum.inl) then
        tupleError P i₀ G (f ∘ Sum.inl) (f ∘ Sum.inr) else 0 := by
  unfold localEditTest
  rw [witness_clone, tupleError_clone]

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem localEditTest_clone_zero (P : KGraph k (Fin m)) (i₀ : Fin m)
    (hP : PairCoveredOn P.toPalette Finset.univ) (f : Fin m ⊕ Fin k → Fin m) :
    localEditTest P i₀ (P.clone f) = 0 := by
  unfold localEditTest
  split
  next ha =>
    rw [tupleError_eq_disagreement, ← clone_eq_recovered P i₀ hP f Sum.inl ha]
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0)]
  next => rfl

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
def witnessProbability (P : KGraph k (Fin m)) (G : KGraph k (Fin N)) : ℝ :=
  mean (piWeight (fun _ : Fin m => uniformFinWeight N))
    (fun a => if Witness P G a then (1 : ℝ) else 0)

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
def weightedEditLoss (P : KGraph k (Fin m)) (i₀ : Fin m)
    (G : KGraph k (Fin N)) : ℝ :=
  mean (piWeight (fun _ : Fin m => uniformFinWeight N))
    (fun a => if Witness P G a then
      labeledEditDistance G (P.clone (label P i₀ G a)) else 0)

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem witness_iff_homFunctions (P : KGraph k (Fin m)) (G : KGraph k (Fin N))
    (a : Fin m → Fin N) : Witness P G a ↔ a ∈ homFunctions P.toPalette G.toPalette := by
  constructor
  · intro ha
    exact mem_homFunctions.mpr (witnessHom P G a ha).toPalette.map_tuple
  · intro ha
    exact (KGraph.Hom.ofPalette ⟨a, mem_homFunctions.mp ha⟩).map_edge

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem witnessProbability_eq_homDensity (P : KGraph k (Fin m))
    (G : KGraph k (Fin N)) : witnessProbability P G = finiteHomDensity ⟨m, P⟩ G := by
  unfold witnessProbability finiteHomDensity
  rw [homDensity_eq_mean]
  congr 2
  · exact Subsingleton.elim _ _
  · funext a
    simp only [witness_iff_homFunctions, WeightedKernel.indicator]
    split_ifs <;> rfl

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem mean_localEditTest (P : KGraph k (Fin m)) (i₀ : Fin m)
    (G : KGraph k (Fin N)) :
    mean (piWeight (fun _ : Fin m ⊕ Fin k => uniformFinWeight N))
      (fun f => localEditTest P i₀ (G.clone f)) = weightedEditLoss P i₀ G := by
  simp_rw [localEditTest_clone]
  have hm : mean (piWeight (fun _ : Fin m ⊕ Fin k => uniformFinWeight N))
      (fun f => if Witness P G (f ∘ Sum.inl) then
        tupleError P i₀ G (f ∘ Sum.inl) (f ∘ Sum.inr) else 0) =
      mean (piWeight (fun _ : Fin m => uniformFinWeight N))
        (fun a => mean (piWeight (fun _ : Fin k => uniformFinWeight N))
          (fun t => if Witness P G a then tupleError P i₀ G a t else 0)) := by
    convert mean_pi_sum (uniformFinWeight N)
      (fun (a : Fin m → Fin N) (t : Fin k → Fin N) =>
        if Witness P G a then tupleError P i₀ G a t else 0) using 1
    all_goals congr! 3
  rw [hm]
  unfold weightedEditLoss
  apply congrArg (mean (piWeight (fun _ : Fin m => uniformFinWeight N)))
  funext a
  by_cases ha : Witness P G a
  · simp only [ite_eq_left ha]
    simp_rw [tupleError_eq_disagreement]
    exact mean_tuple_disagreement G (P.clone (label P i₀ G a))
  · simp only [ite_eq_right ha, mean, mul_zero, Finset.sum_const_zero]

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem weightedEditLoss_nonneg (P : KGraph k (Fin m)) (i₀ : Fin m)
    (G : KGraph k (Fin N)) : 0 ≤ weightedEditLoss P i₀ G := by
  apply mean_nonneg
  · intro a
    exact Finset.prod_nonneg (fun _ _ => by unfold uniformFinWeight; positivity)
  · intro a
    split
    · exact mul_nonneg editScale_nonneg (Nat.cast_nonneg _)
    · exact le_refl 0

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem template_self_test_pos (T : FiniteWeightedTemplate k)
    (P : KGraph k (Fin T.classCount)) (hpalette : T.palette = P.toPalette) :
    0 < (T.profile ⟨T.classCount, P⟩ : ℝ) := by
  change 0 < homDensity P.toPalette T.palette T.weight
  rw [hpalette]
  unfold homDensity mass
  apply Finset.sum_pos'
  · intro f _
    exact Finset.prod_nonneg (fun i _ => (T.positive (f i)).le)
  · refine ⟨id, mem_homFunctions.mpr (fun t ht => by simpa only [Function.id_comp] using ht), ?_⟩
    exact Finset.prod_pos (fun i _ => T.positive i)

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem tendsto_weightedEditLoss (T : FiniteWeightedTemplate k)
    (P : KGraph k (Fin T.classCount)) (hpalette : T.palette = P.toPalette)
    (hP : PairCoveredOn P.toPalette Finset.univ) (i₀ : Fin T.classCount)
    {n : ℕ → ℕ} (G : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : ∀ᶠ j in atTop, 0 < n j)
    (hlim : ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (G j))
      atTop (𝓝 (T.profile A : ℝ))) :
    Tendsto (fun j => weightedEditLoss P i₀ (G j)) atTop (𝓝 0) := by
  have hzero : graphExpectation T.profile (localEditTest P i₀) = 0 := by
    simp only [FiniteWeightedTemplate.profile, hpalette]
    rw [graphExpectation_weighted P T.probability]
    simp_rw [localEditTest_clone_zero P i₀ hP]
    simp only [mean, mul_zero, Finset.sum_const_zero]
  have h := tendsto_mean_clone_of_homLimit G hn T.profile hlim (localEditTest P i₀)
  simpa only [mean_localEditTest, hzero] using h

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem exists_anchor_edit_le (P : KGraph k (Fin m)) (i₀ : Fin m)
    (G : KGraph k (Fin N)) (hp : 0 < witnessProbability P G) :
    ∃ a : Fin m → Fin N, Witness P G a ∧
      labeledEditDistance G (P.clone (label P i₀ G a)) ≤
        weightedEditLoss P i₀ G / witnessProbability P G := by
  let S := Finset.univ.filter (Witness P G)
  have hS : S.Nonempty := by
    by_contra h
    have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hn (a : Fin m → Fin N) : ¬ Witness P G a := by
      intro ha
      have hm : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      rw [hempty] at hm
      exact Finset.notMem_empty a hm
    simp only [witnessProbability, hn, ite_false, mean, mul_zero,
      Finset.sum_const_zero, lt_self_iff_false] at hp
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S
    (fun a => labeledEditDistance G (P.clone (label P i₀ G a))) hS
  refine ⟨a, (Finset.mem_filter.mp ha).2, (le_div_iff₀ hp).mpr ?_⟩
  have he : labeledEditDistance G (P.clone (label P i₀ G a)) * witnessProbability P G =
      mean (piWeight (fun _ : Fin m => uniformFinWeight N))
        (fun b => if Witness P G b then labeledEditDistance G (P.clone (label P i₀ G a)) else 0) := by
    rw [witnessProbability, ← mean_const_mul]
    congr 1
    funext b
    split <;> simp
  rw [he]
  apply mean_mono
  · intro b
    exact Finset.prod_nonneg (fun _ _ => by unfold uniformFinWeight; positivity)
  · intro b
    by_cases hb : Witness P G b
    · simp only [ite_eq_left hb]
      exact hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    · simp only [ite_eq_right hb, le_refl]

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
def selectedLabel (P : KGraph k (Fin m)) (i₀ : Fin m) (G : KGraph k (Fin N)) :
    Fin N → Fin m :=
  if hp : 0 < witnessProbability P G then
    label P i₀ G (Classical.choose (exists_anchor_edit_le P i₀ G hp))
  else fun _ => i₀

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
/-- A hom-convergent sequence has actual finite partitions whose labelled
edit discrepancy from the fixed supporting relation tends to zero. -/
theorem tendsto_edit_selectedLabel (T : FiniteWeightedTemplate k)
    (P : KGraph k (Fin T.classCount)) (hpalette : T.palette = P.toPalette)
    (hP : PairCoveredOn P.toPalette Finset.univ) (i₀ : Fin T.classCount)
    {n : ℕ → ℕ} (G : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : ∀ᶠ j in atTop, 0 < n j)
    (hlim : ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (G j))
      atTop (𝓝 (T.profile A : ℝ))) :
    Tendsto (fun j => labeledEditDistance (G j)
      (P.clone (selectedLabel P i₀ (G j)))) atTop (𝓝 0) := by
  have hp := template_self_test_pos T P hpalette
  have hprob : Tendsto (fun j => witnessProbability P (G j))
      atTop (𝓝 (T.profile ⟨T.classCount, P⟩ : ℝ)) := by
    simpa only [witnessProbability_eq_homDensity] using hlim ⟨T.classCount, P⟩
  have hweighted := tendsto_weightedEditLoss T P hpalette hP i₀ G hn hlim
  have hratio := hweighted.div hprob (ne_of_gt hp)
  simp only [zero_div] at hratio
  apply squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg editScale_nonneg (Nat.cast_nonneg _)) ?_ hratio
  filter_upwards [hprob.eventually (lt_mem_nhds hp)] with j hj
  rw [selectedLabel, dite_eq_left hj]
  exact (Classical.choose_spec (exists_anchor_edit_le P i₀ (G j) hj)).2

end SingletonTransfer.Structure.PairCoveredTemplate
