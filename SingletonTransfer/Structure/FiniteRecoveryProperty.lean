module

public import SingletonTransfer.Structure.ApproximationQuantifiers
public import SingletonTransfer.Structure.PartitionJoinEquiv

/-!
# Actual finite outputs of canonical approximation

The output consists of a partition of the original vertices, a spanning
hom-free subgraph on its data fibre, and the canonical join on those same
vertices.  The bounds use actual class sizes and actual unordered edge edits.
The final equivalence converts a conclusion along every genuine near-extremal
sequence to the uniform epsilon--delta statement for finite graphs.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u v z
variable {k : ℕ} {ι : Type u} {C : ι → Type v} {Z : Type z}

/-- A concrete finite canonical-join approximation on the original vertex set. -/
def FiniteCanonicalApproximation (F : ∀ i, KGraph k (C i)) (H : KGraph k Z)
    (q : ℕ) (α b w ε : ℝ) {n : ℕ} (G : KGraph k (Fin n)) : Prop :=
  ∃ label : Fin n → Option (Fin q),
  ∃ B : KGraph k (labelFiber label none),
    B.edges ⊆ (G.induce (labelFiber label none)).edges ∧
    HomFreeFamily F B ∧
    ¬ Nonempty (Hom H (partitionJoinOn label B)) ∧
    (∀ i : Fin q,
      |((labelFiber label (some i)).card : ℝ) - w * n| ≤ ε * n) ∧
    |((labelFiber label none).card : ℝ) - b * n| ≤ ε * n ∧
    (edgeDisagreement G (partitionJoinOn label B) : ℝ) ≤ ε * (n : ℝ) ^ k ∧
    α - ε ≤ B.uniformValue

theorem FiniteCanonicalApproximation.mono
    {F : ∀ i, KGraph k (C i)} {H : KGraph k Z} {q n : ℕ} {α b w ε ε' : ℝ}
    {G : KGraph k (Fin n)} (h : FiniteCanonicalApproximation F H q α b w ε G)
    (hε : ε ≤ ε') : FiniteCanonicalApproximation F H q α b w ε' G := by
  obtain ⟨label, B, hsub, hfree, hH, hroot, hdata, hedit, hdensity⟩ := h
  refine ⟨label, B, hsub, hfree, hH, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hroot i).trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n))
  · exact hdata.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n))
  · exact hedit.trans (mul_le_mul_of_nonneg_right hε (by positivity))
  · exact (sub_le_sub_left hε α).trans hdensity

theorem abs_card_sub_mass_le_of_fraction (m n : ℕ) (hn : 0 < n) (a ε : ℝ)
    (h : |(m : ℝ) / n - a| ≤ ε) :
    |(m : ℝ) - a * n| ≤ ε * n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : (m : ℝ) - a * n = ((m : ℝ) / n - a) * n := by
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hn')]
  rw [he, abs_mul, abs_of_nonneg hn'.le]
  exact mul_le_mul_of_nonneg_right h hn'.le

/-- The labelled normalization controls the actual number of unordered edits. -/
theorem edgeDisagreement_le_of_labeledEditDistance {n : ℕ} (hn : 0 < n)
    (G J : KGraph k (Fin n)) {ε : ℝ} (h : labeledEditDistance G J ≤ ε) :
    (edgeDisagreement G J : ℝ) ≤ ε * (n : ℝ) ^ k := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn' k
  have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hnorm : (k.factorial : ℝ) * edgeDisagreement G J / (n : ℝ) ^ k ≤ ε := by
    simpa only [labeledEditDistance, editScale, Fintype.card_fin, div_mul_eq_mul_div] using h
  have hprod := (div_le_iff₀ hp).mp hnorm
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hf).trans hprod

private theorem eventually_abs_sub_le {f : ℕ → ℝ} {a ε : ℝ}
    (hf : Tendsto f atTop (nhds a)) (hε : 0 < ε) :
    ∀ᶠ j in atTop, |f j - a| ≤ ε := by
  filter_upwards [hf.eventually (Metric.ball_mem_nhds a hε)] with j hj
  exact le_of_lt (by simpa only [Metric.mem_ball, Real.dist_eq] using hj)

/-- Actual limiting partitions and actual data graphs give the finite conclusion
for every positive error, eventually along the sequence. -/
theorem eventually_finiteCanonicalApproximation
    (F : ∀ i, KGraph k (C i)) (H : KGraph k Z) {q : ℕ} (α b w : ℝ)
    (N : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (N j)))
    (label : (j : ℕ) → Fin (N j) → Option (Fin q))
    (B : (j : ℕ) → KGraph k (labelFiber (label j) none))
    (hsub : ∀ j, (B j).edges ⊆ ((G j).induce (labelFiber (label j) none)).edges)
    (hfree : ∀ j, HomFreeFamily F (B j))
    (hH : ∀ j, ¬ Nonempty (Hom H (partitionJoinOn (label j) (B j))))
    (hN : Tendsto N atTop atTop)
    (hroot : ∀ i : Fin q,
      Tendsto (fun j => ((labelFiber (label j) (some i)).card : ℝ) / N j)
        atTop (nhds w))
    (hdata : Tendsto (fun j => ((labelFiber (label j) none).card : ℝ) / N j)
      atTop (nhds b))
    (hedit : Tendsto (fun j => labeledEditDistance (G j)
      (partitionJoinOn (label j) (B j))) atTop (nhds 0))
    (hdensity : Tendsto (fun j => (B j).uniformValue) atTop (nhds α)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      FiniteCanonicalApproximation F H q α b w ε (G j) := by
  intro ε hε
  have hr : ∀ᶠ j in atTop, ∀ i : Fin q,
      |((labelFiber (label j) (some i)).card : ℝ) / N j - w| ≤ ε := by
    rw [eventually_all]
    exact fun i => eventually_abs_sub_le (hroot i) hε
  have hd := eventually_abs_sub_le hdata hε
  have he := hedit.eventually (gt_mem_nhds hε)
  have hp := hdensity.eventually (lt_mem_nhds (sub_lt_self α hε))
  filter_upwards [hN.eventually (eventually_ge_atTop 1), hr, hd, he, hp]
    with j hnj hrj hdj hej hpj
  have hnpos : 0 < N j := hnj
  refine ⟨label j, B j, hsub j, hfree j, hH j, ?_, ?_, ?_, hpj.le⟩
  · intro i
    exact abs_card_sub_mass_le_of_fraction _ _ hnpos w ε (hrj i)
  · exact abs_card_sub_mass_le_of_fraction _ _ hnpos b ε hdj
  · exact edgeDisagreement_le_of_labeledEditDistance hnpos (G j) _ hej.le

/-- Sequential and uniform formulations are equivalent for the actual finite
canonical-approximation output, including the concrete data graph and edits. -/
theorem finiteCanonicalApproximation_sequential_iff_uniform
    (F : ∀ i, KGraph k (C i)) (H : KGraph k Z) (hH : H.edges.Nonempty)
    (q : ℕ) (α b w : ℝ) :
    SequentialApproximation (fun _ : Unit => H)
      (fun ε _ G => FiniteCanonicalApproximation F H q α b w ε G) ↔
    UniformApproximation (fun _ : Unit => H)
      (fun ε _ G => FiniteCanonicalApproximation F H q α b w ε G) :=
  sequentialApproximation_iff_uniform (fun _ : Unit => H) (fun _ => hH) _

end SingletonTransfer.KGraph
