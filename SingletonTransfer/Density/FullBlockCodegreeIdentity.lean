module

public import SingletonTransfer.Density.GeneralCodegree
public import SingletonTransfer.Density.GeneralCodegreeSample
public import SingletonTransfer.Density.FullBlockDegreeBounds
public import SingletonTransfer.Density.MinCodegreeTests

/-! The single full-block test density equals the actual minimum-codegree threshold. -/

@[expose] public section

namespace SingletonTransfer.GeneralCodegreeDensity

open KGraph TestSystem

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}

theorem realizable_test_of_avoids {F : ∀ i, KGraph k (C i)} {d : ℝ}
    (hd1 : d ≤ 1) (hF : realizable F d) {S : TestSystem k} (f : Fin k)
    (hf : Avoids S f) : TestDensity.realizable F S d := by
  intro η hη N
  obtain ⟨M,hM⟩ := exists_nat_gt (((k-1 : ℕ) : ℝ)^2/η)
  obtain ⟨n,hn,G,hfree,hG⟩ := hF (max N (M+1))
  have hnpos : 0 < n := by omega
  let : Nonempty (Fin n) := ⟨⟨0,hnpos⟩⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  have hMn : (M : ℝ) < n := by exact_mod_cast (show M < n by omega)
  have herror : ((k-1 : ℕ) : ℝ)^2/(n : ℝ) ≤ η := by
    apply (div_le_iff₀ hnR).mpr
    have h := (div_lt_iff₀ hη).mp (hM.trans hMn)
    linarith
  refine ⟨n,(le_max_left _ _).trans hn,G,hfree,?_⟩
  have ht := HasMinCodegree.testDense_of_avoids G f hf hd1
    (by simpa only [Fintype.card_fin] using hG)
  exact ht.mono_error (by simpa only [Fintype.card_fin] using herror)

theorem realizable_of_fullBlock_loss {F : ∀ i, KGraph k (C i)} (f : Fin k)
    {d ε : ℝ} (hd1 : d ≤ 1) (hε : 0 < ε)
    (hF : TestDensity.realizable F (fullBlock f) d) : realizable F (d-ε) := by
  let γ : ℝ := min (ε/2) 1
  have hγ : 0 < γ := lt_min (by positivity) zero_lt_one
  have hγ1 : γ ≤ 1 := min_le_right _ _
  have hγε : 2*γ ≤ ε := by have h := min_le_left (ε/2) (1 : ℝ); dsimp [γ]; linarith
  obtain ⟨M,hM⟩ := SamplingBounds.eventually_small_prefix_failure (k-1) 1 0 hγ
  intro N
  let m := max M N
  obtain ⟨δ,hδ,L,hL⟩ := hM m (le_max_left _ _)
  obtain ⟨n,hn,G,hfree,hG⟩ := hF (γ*δ) (mul_pos hγ hδ) L
  obtain ⟨hnpos,hm,hbudget⟩ := hL n hn
  let : Nonempty (Fin n) := ⟨⟨0,hnpos⟩⟩
  have hbad : SamplingProbability.finiteProb (fun x : OtherPositions f → Fin n =>
      ¬ (d-γ)*Fintype.card (Fin n) ≤ (G.completions f x).card) ≤ δ := by
    have hb := TestDense.fullBlock_bad_prefix_bound G f hG hγ
    have heq : γ*δ/γ = δ := by field_simp
    rw [heq] at hb
    exact hb
  have hbudget' : (m : ℝ)^2/Fintype.card (Fin n) + (m : ℝ)^(k-1)*
      (δ+Real.exp (-γ^2*(m : ℝ)/2)) < 1 := by
    simpa only [Fintype.card_fin,Nat.cast_one,Nat.cast_zero,zero_div,add_zero,one_mul] using hbudget
  obtain ⟨g,hg⟩ := G.sample_of_prefix_budget f m (by linarith only [hd1,hγ])
    hγ hγ1 hδ.le hm hbad hbudget'
  refine ⟨m,le_max_right _ _,G.clone g,?_,?_⟩
  · exact fun i => (hfree i).precomp (G.cloneEmbedding g g.injective)
  · exact hg.mono (mul_le_mul_of_nonneg_right (by linarith only [hγε]) (Nat.cast_nonneg _))

theorem density_eq_fullBlock {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (f : Fin k) :
    density F = TestDensity.density F (fullBlock f) := by
  apply le_antisymm
  · apply density_le hF
    intro d hd
    exact TestDensity.le_density ⟨hd.1,hd.2.1,
      realizable_test_of_avoids hd.2.1 hd.2.2 f (fullBlock_avoids f)⟩
  · apply TestDensity.density_le hF
    intro d hd
    apply le_of_forall_sub_le
    intro ε hε
    by_cases hnonneg : 0 ≤ d-ε
    · exact le_density ⟨hnonneg,by linarith [hd.2.1],
        realizable_of_fullBlock_loss f hd.2.1 hε hd.2.2⟩
    · exact (le_of_not_ge hnonneg).trans (density_nonneg hF)

end SingletonTransfer.GeneralCodegreeDensity
