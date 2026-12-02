module

public import SingletonTransfer.Cherry.ObservationLaws
public import SingletonTransfer.Hypergraph.OrderedPairNaturality
public import SingletonTransfer.Palette.ProfileCompletion
public import SingletonTransfer.Weighted.FiniteProbabilityInstances

/-!
# An actual weighted palette extracted from a homogeneous evaluation model

The finite retained profile set has positive mass, and every pair of its
colors has the required completion degree. Small marginal letters and
the reference-law approximation account for the entire degree loss.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.EvaluationModel

open WeightedKernel Regularity

universe u v
attribute [local instance] Classical.propDecidable
variable {Q D : ℕ} {I : Type u} {X : Type v} [LinearOrder I] [Fintype X]

def relationPalette (M : EvaluationModel Q I X) (e : Face 3 I) : Palette 3 (Fin Q) :=
  ⟨M.relation e⟩

theorem retained_reference_palette_degree
    (M : EvaluationModel Q I X) {d η σ ζ : ℝ}
    (hdense : M.CompletionDense d) (hM : M.Homogeneous D η) (hD : 3 ≤ D)
    (e : Face 3 I) (p₀ : Face 2 I) (v₀ : Fin 3 → I) (hv₀ : ∀ g, p₀.InGap g (v₀ g))
    (hσ : 0 < σ) (hσone : σ < 1) (hζ : 0 ≤ ζ) (hηζ : η < ζ)
    (hη : η ≤ σ/4) (hsmall : 3 * (Q : ℝ) * ζ ≤ σ/4) :
    let p := M.threeGapLaw p₀ v₀
    let S := retainedProfiles p ζ
    0 < mass p S ∧ 1 - σ/4 ≤ mass p S ∧
      Palette.IsProbabilityWeight (normalizedRestriction p S) ∧
      (((M.relationPalette e).profilePalette).induce S).CompletionDegreeAtLeast
        (normalizedRestriction p S) (d-σ) := by
  let p := M.threeGapLaw p₀ v₀
  let S := retainedProfiles p ζ
  have hp : Palette.IsProbabilityWeight p := M.probability_threeGapLaw p₀ v₀
  have hpc : @Palette.IsProbabilityWeight (Fin 3 → Fin Q)
      (@Pi.instFintype (Fin 3) (fun _ => Fin Q) (Classical.decEq _)
        (Fin.fintype 3) (fun _ => Fin.fintype Q)) p :=
    (probabilityWeight_instances _ _ p).mp hp
  have hmass : 1 - σ/4 ≤ mass p S := by
    have h := one_sub_le_mass_retainedProfiles (J := Fin 3) (A := Fin Q) (p := p) hpc hζ
    have h' : 1 - 3 * (Q : ℝ) * ζ ≤ mass p S := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using h
    linarith only [h', hsmall]
  have hdiscard : mass p Sᶜ ≤ σ/4 := by
    rw [mass_compl_eq_one_sub hp]
    linarith only [hmass]
  have hpos : 0 < mass p S := lt_of_lt_of_le (by linarith only [hσone]) hmass
  have hclose (i : Fin 3) :
      lawDistance (Palette.pushWeight
        (M.evaluation (KGraph.faceTuple e.val e.property i) (e.val.orderEmbOfFin e.property i))
        (M.weight (KGraph.faceTuple e.val e.property i))) (profileMarginal p i) ≤ η := by
    have hi := hM.singleLaw_distance (by omega)
      (KGraph.faceTuple e.val e.property i) p₀ i (e.val.orderEmbOfFin e.property i) (v₀ i)
      (Face.faceTuple_inGap e i) (hv₀ i)
    change lawDistance (M.singleLaw (KGraph.faceTuple e.val e.property i)
      (e.val.orderEmbOfFin e.property i)) (profileMarginal (M.threeGapLaw p₀ v₀) i) ≤ η
    rw [M.profileMarginal_threeGapLaw p₀ v₀ i]
    exact hi.le
  have hdegree := Palette.retained_profilePalette_completion
    (X := fun _ : Fin 3 => X) (p := p) (M.relationPalette e)
    (fun i => M.evaluation (KGraph.faceTuple e.val e.property i) (e.val.orderEmbOfFin e.property i))
    (fun i => M.probability (KGraph.faceTuple e.val e.property i)) (hdense e)
    hp hηζ hclose hpos
  refine ⟨hpos, hmass, isProbabilityWeight_normalizedRestriction hp.1 S hpos, ?_⟩
  apply hdegree.mono
  have hle : d - σ ≤ d - η - mass p Sᶜ := by
    linarith only [hdiscard, hη, hσ]
  convert hle using 1
  congr 2
  ext θ
  simp only [Finset.mem_compl]
  rfl

end SingletonTransfer.Cherry.EvaluationModel
