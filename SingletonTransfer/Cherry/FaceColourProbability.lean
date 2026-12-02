module

public import SingletonTransfer.Cherry.LinkConcentration
public import SingletonTransfer.Cherry.SamplingParameters
public import SingletonTransfer.Weighted.SetSections

/-! A uniform positive probability of actual cherry density under independent pair coloring. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel Cherry
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {C : Type u} [Fintype C] [DecidableEq C]

def cherryDenseColourings (P : Palette 3 C) (d ε : ℝ) :
    Finset (Face 2 (Fin n) → C) :=
  Finset.univ.filter fun χ => (P.graphOfFaceColours χ).TestDense CherryDensity.tests d ε

@[simp] theorem mem_cherryDenseColourings (P : Palette 3 C) (d ε : ℝ)
    (χ : Face 2 (Fin n) → C) :
    χ ∈ cherryDenseColourings P d ε ↔
      (P.graphOfFaceColours χ).TestDense CherryDensity.tests d ε := by
  simp only [cherryDenseColourings,Finset.mem_filter,Finset.mem_univ,true_and]

theorem cherryDenseColourings_mass_lower (P : Palette 3 C) {μ : C → ℝ}
    (hμ : IsProbabilityWeight μ) (hn : 0 < n) {d ε : ℝ}
    (hd1 : d ≤ 1) (hP : P.CompletionDegreeAtLeast μ d) (hε : 0 ≤ ε)
    (hcollision : 3*(n : ℝ) ≤ ε*(n : ℝ)^2/2) :
    1-(n : ℝ)*(4 : ℝ)^n*Real.exp (-(ε^2/8)*(n : ℝ)^2) ≤
      mass (piWeight (fun _ : Face 2 (Fin n) => μ)) (cherryDenseColourings P d ε) := by
  let ω := piWeight (fun _ : Face 2 (Fin n) => μ)
  have hω : IsProbabilityWeight ω := isProbabilityWeight_pi (fun _ : Face 2 (Fin n) => hμ)
  let T := Fin n × Finset (Fin n) × Finset (Fin n)
  let bad (t : T) : Finset (Face 2 (Fin n) → C) := Finset.univ.filter fun χ =>
    (((P.graphOfFaceColours χ).cherryLink t.1 t.2.1 t.2.2).card : ℝ) <
      d*(t.2.1.card : ℝ)*t.2.2.card-ε*(n : ℝ)^2
  let U : Finset (Face 2 (Fin n) → C) := Finset.univ.biUnion bad
  let D : Finset (Face 2 (Fin n) → C) := Finset.univ.filter fun χ =>
    ¬ (P.graphOfFaceColours χ).TestDense CherryDensity.tests d ε
  have hbad (t : T) : mass ω (bad t) ≤ Real.exp (-(ε^2/8)*(n : ℝ)^2) := by
    rw [← mean_indicator]
    have he : indicator (bad t) = fun χ =>
        if (((P.graphOfFaceColours χ).cherryLink t.1 t.2.1 t.2.2).card : ℝ) <
          d*(t.2.1.card : ℝ)*t.2.2.card-ε*(n : ℝ)^2 then 1 else 0 := by
      funext χ
      simp only [indicator,bad,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [he]
    exact cherryLink_bad_mass_le P hμ hn hd1 hP hε hcollision t.1 t.2.1 t.2.2
  have hcover : D ⊆ U := by
    intro χ hχ
    have hχbad := (Finset.mem_filter.mp hχ).2
    by_contra hχU
    apply hχbad
    apply KGraph.testDense_cherry_of_links
    intro v A B
    simp only [Fintype.card_fin]
    by_contra hlink
    apply hχU
    exact Finset.mem_biUnion.mpr ⟨(v,A,B),Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge hlink⟩⟩
  have hcard : (Fintype.card T : ℝ) = (n : ℝ)*(4 : ℝ)^n := by
    simp only [T,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← mul_pow]
    norm_num
  have hD : mass ω D ≤ (n : ℝ)*(4 : ℝ)^n*Real.exp (-(ε^2/8)*(n : ℝ)^2) := by
    calc
      _ ≤ mass ω U := mass_mono hω.1 hcover
      _ ≤ ∑ t : T, mass ω (bad t) := mass_biUnion_le hω.1 Finset.univ bad
      _ ≤ ∑ _t : T, Real.exp (-(ε^2/8)*(n : ℝ)^2) :=
        Finset.sum_le_sum fun t _ => hbad t
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
  have hpartition : mass ω (cherryDenseColourings P d ε)+mass ω D = 1 := by
    rw [← mean_indicator,← mean_indicator,← mean_add]
    have he : (fun χ => indicator (cherryDenseColourings P d ε) χ+indicator D χ) =
        fun _ => (1 : ℝ) := by
      funext χ
      by_cases hχ : (P.graphOfFaceColours χ).TestDense CherryDensity.tests d ε
      · simp only [indicator,mem_cherryDenseColourings,D,Finset.mem_filter,Finset.mem_univ,
          true_and,hχ,not_true_eq_false,ite_true,ite_false,add_zero]
      · simp only [indicator,mem_cherryDenseColourings,D,Finset.mem_filter,Finset.mem_univ,
          true_and,hχ,not_false_eq_true,ite_true,ite_false,zero_add]
    rw [he]
    exact mean_const hω 1
  linarith only [hpartition,hD]

theorem exists_uniform_cherry_colour_order {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ ∀ (C : Type u) [Fintype C] [DecidableEq C]
      (P : Palette 3 C) (μ : C → ℝ), IsProbabilityWeight μ → ∀ d : ℝ, d ≤ 1 →
      P.CompletionDegreeAtLeast μ d →
      (1/2 : ℝ) < mass (piWeight (fun _ : Face 2 (Fin n) => μ))
        (cherryDenseColourings P d ε) := by
  obtain ⟨n,hn,hnpos,hcollision,hfailure⟩ := exists_cherry_sampling_size hε N
  refine ⟨n,hn,hnpos,?_⟩
  intro C inst instDec P μ hμ d hd hP
  have h := cherryDenseColourings_mass_lower P hμ hnpos hd hP hε.le hcollision
  linarith only [h,hfailure]

end SingletonTransfer.Palette
