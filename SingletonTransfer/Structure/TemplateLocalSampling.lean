module

public import SingletonTransfer.Structure.InducedProfileRestriction
public import SingletonTransfer.Structure.EditHomDensity
public import SingletonTransfer.Structure.TemplateProfileEditLaw

/-!
# Local finite graph tests are continuous functions of the homomorphism profile

The sampling uses actual independent vertex maps and the actual clone graph.
Finite inclusion--exclusion handles arbitrary real tests of the whole sampled
graph, including negative edge tests. Weighted finite supports are treated
exactly, without a sampling or edit-convergence assumption.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.TemplateSampling

open KGraph Palette WeightedKernel Filter
open scoped BigOperators Topology symmDiff
attribute [local instance] Classical.propDecidable

universe u v w
variable {k m N : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

theorem moment_weighted (P : KGraph k (Fin m)) {w : Fin m → ℝ}
    (hw : IsProbabilityWeight w) (S : Finset (InducedProfile.Edge k V)) :
    homDensity (finiteTestOf (InducedProfile.graph S)).2.toPalette P.toPalette w =
      mean (piWeight (fun _ : V => w))
        (fun f => if S ⊆ InducedProfile.observation P f then (1 : ℝ) else 0) := by
  change homDensity ((InducedProfile.graph S).relabel (Fintype.equivFin V)).toPalette
    P.toPalette w = _
  rw [Structure.homDensity_relabel _ _ _ hw, homDensity_eq_mean]
  simp only [InducedProfile.subset_observation_iff_hom]
  congr 2
  · exact Subsingleton.elim _ _
  · funext f
    by_cases hf : f ∈ homFunctions (InducedProfile.graph S).toPalette P.toPalette
    · simp only [indicator, ite_eq_left hf]
    · simp only [indicator, ite_eq_right hf]

theorem mass_weighted (P : KGraph k (Fin m)) {w : Fin m → ℝ}
    (hw : IsProbabilityWeight w) (A : Finset (InducedProfile.Edge k V)) :
    InducedProfile.mass (weightedHomProfile P.toPalette w hw) A =
      mean (piWeight (fun _ : V => w))
        (fun f => if A = InducedProfile.observation P f then (1 : ℝ) else 0) := by
  unfold InducedProfile.mass
  have hm : (fun S : Finset (InducedProfile.Edge k V) =>
      (weightedHomProfile P.toPalette w hw (finiteTestOf (InducedProfile.graph S)) : ℝ)) =
      (fun S => mean (piWeight (fun _ : V => w))
        (fun f => if S ⊆ InducedProfile.observation P f then (1 : ℝ) else 0)) := by
    funext S
    exact moment_weighted P hw S
  rw [hm]
  exact InducedProfile.atomWeight_mean _ _ _

def graphExpectation (p : HomProfile k) (F : KGraph k V → ℝ) : ℝ :=
  InducedProfile.expectation p (fun S => F (InducedProfile.graph S))

theorem continuous_graphExpectation (F : KGraph k V → ℝ) :
    Continuous (fun p : HomProfile k => graphExpectation p F) :=
  InducedProfile.continuous_expectation _

theorem graphExpectation_finite (G : KGraph k (Fin N)) (hN : 0 < N)
    (F : KGraph k V → ℝ) :
    graphExpectation (finiteHomProfile G hN) F =
      mean (piWeight (fun _ : V => uniformFinWeight N)) (fun f => F (G.clone f)) := by
  rw [graphExpectation, InducedProfile.expectation_finite G hN]
  simp only [InducedProfile.observation, InducedProfile.graph_coordinates]

theorem graphExpectation_weighted (P : KGraph k (Fin m)) {w : Fin m → ℝ}
    (hw : IsProbabilityWeight w) (F : KGraph k V → ℝ) :
    graphExpectation (weightedHomProfile P.toPalette w hw) F =
      mean (piWeight (fun _ : V => w)) (fun f => F (P.clone f)) := by
  change (∑ A, InducedProfile.mass (weightedHomProfile P.toPalette w hw) A *
    F (InducedProfile.graph A)) = _
  simp_rw [mass_weighted P hw, ← mean_mul_const]
  rw [← mean_sum]
  unfold mean
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  simp only [ite_mul, zero_mul]
  simp [InducedProfile.observation]

/-- Every fixed local finite test converges under actual hom-density convergence. -/
theorem tendsto_mean_clone_of_homLimit
    {n : ℕ → ℕ} (G : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : ∀ᶠ j in atTop, 0 < n j) (p : HomProfile k)
    (hlim : ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (G j))
      atTop (𝓝 (p A : ℝ))) (F : KGraph k V → ℝ) :
    Tendsto (fun j => mean (piWeight (fun _ : V => uniformFinWeight (n j)))
      (fun f => F ((G j).clone f))) atTop (𝓝 (graphExpectation p F)) := by
  let p' (j : ℕ) : HomProfile k :=
    if hj : 0 < n j then finiteHomProfile (G j) hj else p
  have hp : Tendsto p' atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro A
    apply tendsto_subtype_rng.mpr
    apply (hlim A).congr'
    filter_upwards [hn] with j hj
    simp only [p', dite_eq_left hj, finiteHomProfile]
  apply ((continuous_graphExpectation F).tendsto p |>.comp hp).congr'
  filter_upwards [hn] with j hj
  simp only [Function.comp_apply, p', dite_eq_left hj]
  exact graphExpectation_finite (G j) hj F

omit [DecidableEq V] in
theorem mean_pi_sum {A : Type v} {B : Type w} [Fintype A] [Fintype B]
    (w : V → ℝ) (F : (A → V) → (B → V) → ℝ) :
    mean (piWeight (fun _ : A ⊕ B => w))
      (fun f => F (f ∘ Sum.inl) (f ∘ Sum.inr)) =
      mean (piWeight (fun _ : A => w))
        (fun a => mean (piWeight (fun _ : B => w)) (F a)) := by
  have he : mean (piWeight (fun _ : A ⊕ B => w))
      (fun f => F (f ∘ Sum.inl) (f ∘ Sum.inr)) =
      ∑ p : (A → V) × (B → V),
        (piWeight (fun _ : A => w) p.1 * piWeight (fun _ : B => w) p.2) * F p.1 p.2 := by
    apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B V)
    intro f
    change piWeight (fun _ : A ⊕ B => w) f * F (f ∘ Sum.inl) (f ∘ Sum.inr) = _
    congr 1
    exact Fintype.prod_sum_type _
  rw [he, Fintype.sum_prod_type]
  simp only [mean, Finset.mul_sum, mul_assoc]

/-- The actual tuple disagreement average is precisely the normalized
unordered edge discrepancy. -/
theorem mean_tuple_disagreement (G H : KGraph k (Fin N)) :
    mean (piWeight (fun _ : Fin k => uniformFinWeight N))
      (fun t => ((if tupleEdge t ∈ G.edges then (1 : ℝ) else 0) -
        (if tupleEdge t ∈ H.edges then (1 : ℝ) else 0)) ^ 2) =
      labeledEditDistance G H := by
  have he (t : Fin k → Fin N) :
      ((if tupleEdge t ∈ G.edges then (1 : ℝ) else 0) -
        (if tupleEdge t ∈ H.edges then (1 : ℝ) else 0)) ^ 2 =
      indicator (editDifferenceGraph G H).toPalette.tuples t := by
    simp only [indicator, mem_toPalette, editDifferenceGraph, Finset.mem_symmDiff]
    by_cases hG : tupleEdge t ∈ G.edges <;> by_cases hH : tupleEdge t ∈ H.edges <;>
      simp [hG, hH]
  simp_rw [he]
  rw [mean_indicator]
  rw [← uniformValue_editDifferenceGraph]
  simp only [mass, piWeight, uniformFinWeight, uniformValue, weightedValue, Fintype.card_fin]

end SingletonTransfer.Structure.TemplateSampling
