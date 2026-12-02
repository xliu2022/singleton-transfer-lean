module

public import SingletonTransfer.Density.Directed
public import SingletonTransfer.Density.DirectedSampleMass
public import SingletonTransfer.Density.DirectedCopySampling
public import SingletonTransfer.Density.SamplingPrefixHalfBudget

/-! Actual injective directed copy counts above the extremal threshold. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.DirectedDensity

open Palette SamplingProbability

universe u v
attribute [local instance] Classical.propDecidable
variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]

theorem exists_supersaturation (F : ∀ i, Palette 3 (C i))
    (hF : ∀ i, (F i).tuples.Nonempty) {d : ℝ}
    (hd : density F < d) (hd1 : d ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ G : Palette 3 (Fin n),
        G.HasMinCodegree (d*n) → ∃ i,
          δ*(n : ℝ)^Fintype.card (C i) < ((embeddingFunctions (F i) G).card : ℝ) := by
  let ε := (d-density F)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hd)
  have hbase := density_nonneg hF
  have hε1 : ε ≤ 1 := by dsimp [ε]; linarith only [hbase,hd1]
  have hlevel0 : 0 ≤ d-ε := by dsimp [ε]; linarith only [hd,hbase]
  have hlevel1 : d-ε ≤ 1 := by linarith only [hε,hd1]
  have hlevel : density F < d-ε := by dsimp [ε]; linarith only [hd]
  obtain ⟨N₀,hforce⟩ := eventually_not_free hlevel0 hlevel1 hlevel
  obtain ⟨M,hM⟩ := SamplingBounds.eventually_half_prefix_failure 2 3 4 hε
  let m := max M (max N₀ 1)
  obtain ⟨δ₀,hδ₀,N₁,hN₁⟩ := hM m (le_max_left _ _)
  let K := Fintype.card (Σ i, C i ↪ Fin m)
  let δ : ℝ := 1/(2*((K : ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδK : (K : ℝ)*δ < 1/2 := by
    dsimp [δ]
    rw [← mul_div_assoc,mul_one]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2*((K : ℝ)+1))).mpr
    linarith
  refine ⟨δ,hδ,max 1 N₁,by omega,?_⟩
  intro n hn G hG
  obtain ⟨hnpos,hm,hbudget⟩ := hN₁ n (by omega)
  norm_num only [Nat.cast_ofNat] at hm hbudget
  let : Nonempty (Fin n) := ⟨⟨0,hnpos⟩⟩
  have hbudget' : (m : ℝ)^2/n + 3*(m : ℝ)^2*
      (4/n+Real.exp (-ε^2*(m : ℝ)/2)) < 1/2 := by
    have hsmall : 4/(n : ℝ)+Real.exp (-ε^2*(m : ℝ)/2) ≤
        δ₀+4/n+Real.exp (-ε^2*(m : ℝ)/2) := by linarith only [hδ₀]
    have hmul := mul_le_mul_of_nonneg_left hsmall
      (show 0 ≤ 3*(m : ℝ)^2 by positivity)
    linarith only [hmul,hbudget]
  have hmass := finiteProb_directed_sample_lower G m hd1 hε hε1 hm
    (by simpa only [Fintype.card_fin] using hG)
  simp only [Fintype.card_fin] at hmass
  have hmass' : 1-((m : ℝ)^2/n+3*(m : ℝ)^2*
      (4/n+Real.exp (-ε^2*(m : ℝ)/2))) ≤ finiteProb (fun f : Fin m → Fin n =>
      Function.Injective f ∧ (sampledRainbow G f).HasMinCodegree ((d-ε)*m)) := by
    convert hmass using 1
    exact finiteProb_instances _ _ _ _ _
  have hlarge : (1/2 : ℝ) < finiteProb (fun f : Fin m → Fin n =>
      Function.Injective f ∧ (sampledRainbow G f).HasMinCodegree ((d-ε)*m)) := by
    exact (show (1/2 : ℝ) < 1-((m : ℝ)^2/n+3*(m : ℝ)^2*
      (4/n+Real.exp (-ε^2*(m : ℝ)/2))) by linarith only [hbudget']).trans_le hmass'
  have hcopies : (1/2 : ℝ) < finiteProb (fun f : Fin m → Fin n =>
      Function.Injective f ∧ ¬ FreeFamily F (sampledRainbow G f)) := by
    apply hlarge.trans_le
    apply finiteProb_mono
    rintro f ⟨hf,hdegree⟩
    exact ⟨hf,hforce m (by dsimp [m]; omega) (sampledRainbow G f)
      (sampledRainbow_rainbow G f) hdegree⟩
  by_contra hsmall
  push Not at hsmall
  have hupper := finiteProb_sample_contains_le F G m
    (by simpa only [Fintype.card_fin] using hsmall)
  have hupper' : finiteProb (fun f : Fin m → Fin n =>
      Function.Injective f ∧ ¬ FreeFamily F (sampledRainbow G f)) ≤ (K : ℝ)*δ := by
    convert hupper using 1
    exact finiteProb_instances _ _ _ _ _
  exact (not_lt_of_ge (hupper'.trans hδK.le)) hcopies

end SingletonTransfer.DirectedDensity
