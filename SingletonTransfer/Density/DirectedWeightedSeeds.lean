module

public import SingletonTransfer.Density.DirectedSupersaturation
public import SingletonTransfer.Palette.HomDensityWeights
public import SingletonTransfer.Palette.CompletionRainbow
public import SingletonTransfer.Palette.CompletionRationalApproximation
public import SingletonTransfer.Palette.CountsUniformProjection

/-! A palette-size-independent positive homomorphism count at every directed density surplus. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.DirectedDensity

open Palette WeightedKernel Filter
open scoped BigOperators Topology

universe u v w
attribute [local instance] Classical.propDecidable
variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]

theorem exists_weighted_positive_count_le_one (F : ∀ i, Palette 3 (C i))
    (hF : ∀ i, (F i).tuples.Nonempty) {d : ℝ} (hd : density F < d) (hd1 : d ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type w) [Fintype V] (P : Palette 3 V)
      (μ : V → ℝ), IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ d →
        ∃ i, c ≤ homDensity (F i) P μ := by
  let ε := (d-density F)/4
  have hε : 0 < ε := div_pos (sub_pos.mpr hd) (by norm_num)
  let a := d-2*ε
  have ha : density F < a := by dsimp [a,ε]; linarith only [hd]
  have ha1 : a ≤ 1 := by dsimp [a]; linarith only [hd1,hε]
  obtain ⟨δ,hδ,N,hN,hforce⟩ := exists_supersaturation F hF ha ha1
  obtain ⟨K,hK⟩ := exists_nat_gt (max (N : ℝ) (2/ε)+1)
  have hKN : N ≤ K := by
    exact_mod_cast (show (N : ℝ) ≤ K by linarith only [hK,le_max_left (N : ℝ) (2/ε)])
  have hKpos : 0 < K := hN.trans_le hKN
  have hKloss : 2 ≤ ε*(K : ℝ) := by
    have h : 2/ε < (K : ℝ) := by linarith only [hK,le_max_right (N : ℝ) (2/ε)]
    have h' := (div_lt_iff₀ hε).mp h
    simpa only [mul_comm] using h'.le
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro V inst P μ hμ hP
  have hsize := eventually_floorColorCounts_large hμ K
  have hdeg := eventually_completionDegree_floor_approx P hμ hP hε
  have happrox : ∀ᶠ m : ℕ in atTop, ∀ i,
      homDensity (F i) P (normalizedFloorWeight μ m) < homDensity (F i) P μ+δ/2 := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_homDensity (F i) P).continuousAt.tendsto.comp
      (tendsto_normalizedFloorWeight hμ)).eventually
        (Iio_mem_nhds (lt_add_of_pos_right _ (half_pos hδ)))
  obtain ⟨m,hmSize,hmDeg,hmApprox⟩ := (hsize.and (hdeg.and happrox)).exists
  let r := floorColorCounts μ m
  let n := Fintype.card (Σ x, Fin (r x))
  have hncard : n = ∑ x, r x := by simp only [n,Fintype.card_sigma,Fintype.card_fin]
  have hKn : K ≤ n := by simpa only [hncard,r] using hmSize
  have hn : 0 < n := hKpos.trans_le hKn
  have hnN : N ≤ n := hKN.trans hKn
  have hloss : 2 ≤ ε*(n : ℝ) := hKloss.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hKn) hε.le)
  let Q := P.clone (countsProjection r)
  have hQ : Q.CompletionDegreeAtLeast (uniformFinWeight n) (d-ε) := by
    apply CompletionDegreeAtLeast.clone
    rw [pushWeight_countsProjection_uniform]
    exact hmDeg
  have hQrain : Q.rainbowPart.HasMinCodegree (a*n) :=
    (hQ.rainbowPart_hasMinCodegree hn).mono (by dsimp [a]; nlinarith only [hloss])
  obtain ⟨i,hi⟩ := hforce n hnN Q.rainbowPart hQrain
  have hcount : δ < homDensity (F i) Q.rainbowPart (uniformFinWeight n) := by
    have hp := (lt_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn) (Fintype.card (C i)))).mpr hi
    exact hp.trans_le (embedding_count_le_uniform_homDensity (F i) Q.rainbowPart)
  have hmono : homDensity (F i) Q.rainbowPart (uniformFinWeight n) ≤
      homDensity (F i) Q (uniformFinWeight n) :=
    homDensity_mono (F i) (fun _ ht => (mem_rainbowPart.mp ht).1) (fun _ => by
      unfold uniformFinWeight; positivity)
  have heq : homDensity (F i) Q (uniformFinWeight n) =
      homDensity (F i) P (normalizedFloorWeight μ m) := by
    dsimp only [Q]
    rw [homDensity_clone,pushWeight_countsProjection_uniform]
    rfl
  rw [heq] at hmono
  refine ⟨i,?_⟩
  have hupper := hmApprox i
  linarith only [hcount,hmono,hupper]

theorem exists_weighted_positive_count (F : ∀ i, Palette 3 (C i))
    (hF : ∀ i, (F i).tuples.Nonempty) {d : ℝ} (hd : density F < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type w) [Fintype V] (P : Palette 3 V)
      (μ : V → ℝ), IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ d →
        ∃ i, c ≤ homDensity (F i) P μ := by
  by_cases hd1 : d ≤ 1
  · exact exists_weighted_positive_count_le_one F hF hd hd1
  · refine ⟨1,zero_lt_one,?_⟩
    intro V inst P μ hμ hP
    obtain ⟨v,_⟩ := hμ.exists_pos
    have h := (hP 0 (fun _ => v)).trans (mass_le_one hμ _)
    exact (hd1 h).elim

theorem exists_weighted_positive_sum (F : ∀ i, Palette 3 (C i))
    (hF : ∀ i, (F i).tuples.Nonempty) {d : ℝ} (hd : density F < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type w) [Fintype V] (P : Palette 3 V)
      (μ : V → ℝ), IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ d →
        c ≤ ∑ i, homDensity (F i) P μ := by
  obtain ⟨c,hc,hseed⟩ := exists_weighted_positive_count F hF hd
  refine ⟨c,hc,?_⟩
  intro V inst P μ hμ hP
  obtain ⟨i,hi⟩ := hseed V P μ hμ hP
  exact hi.trans (Finset.single_le_sum
    (fun j _ => homDensity_nonneg (F j) P hμ.1) (Finset.mem_univ i))

end SingletonTransfer.DirectedDensity
