module

public import SingletonTransfer.Regularity.PinnedHostSourceStabilization
public import SingletonTransfer.Regularity.SampledHostFacePalette
public import SingletonTransfer.Regularity.UniformFaceRealizationCoefficient
public import SingletonTransfer.Regularity.PinnedPaletteNumerics
public import SingletonTransfer.Density.RationalSamplingPrefix

/-! # An executable rational cutoff for the pinned counting sample -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition Reduced.Sampling TestSystem

universe u v

attribute [local instance] Classical.propDecidable

def pinnedFaceSampleBound (r b : ℕ) (g : ℚ) : ℕ :=
  max (r + 2) (SamplingBounds.prefixSampleBound (r + 1) (b + 1) (g / 8))

theorem pinnedFaceSampleBound_spec
    (r : ℕ) (hr : 1 ≤ r) (J : Type v) [Fintype J]
    {d : ℝ} (g : ℚ) (hd : 0 ≤ d) (hg : 0 < (g : ℝ)) (hdg : d + (g : ℝ) ≤ 1) :
    ∀ n : ℕ, pinnedFaceSampleBound r (Fintype.card J) g ≤ n →
      ∀ H L : ℕ, ∀ E : FaceRealizationCountingParameters.{u} r H ((g : ℝ) / 64),
        ∃ U : ℕ, 0 < U ∧ ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 0 < N ∧
          ∀ (Host : Type u) [Fintype Host] [DecidableEq Host],
            N ≤ Fintype.card Host → ∀ G : KGraph (r + 2) Host,
              ∀ tests : TestSystem (r + 2), ∀ f : Fin (r + 2),
                Avoids tests f → CoversOthers tests f → G.TestDense tests (d + (g : ℝ)) η →
                ∀ sets : J → Finset Host,
                  (∀ j, (d + (g : ℝ) / 2) * Fintype.card Host ≤ ((sets j).card : ℝ)) →
                  ∀ pins : Finset Host, pins.card ≤ L →
                    ∃ S : RankHostGeometry.{u, u} r Host, ∃ ι : Fin n ↪ S.Index,
                      S.complexity ≤ U ∧
                      S.Good (E.tests S.alphabet)
                        (E.errorSchedule ((g : ℝ) / 64) S.alphabet (Fintype.card S.Index)) (1 / 2) ∧
                      E.cutoff S.alphabet ≤ S.order ∧
                      (∀ j, S.CapturesSet (sets j)) ∧
                      (∀ i (x : S.Vertex i), S.embedding ⟨i, x⟩ ∉ pins) ∧
                      S.DiscardBudget (1 / 2) ∧
                      ((E.geometryPalette S G).restrictIndices ι).HasMinAverageCodegree
                        (fun K => uniformWeight
                          (FacePalette.indexAlphabet (faceAlphabet r S.alphabet) ι K)) (d + (g : ℝ) / 8) ∧
                      ∀ j, (d + (g : ℝ) / 8) * n ≤
                        ((Finset.univ.filter fun v : Fin n =>
                          ι v ∈ S.capturedClasses (sets j)).card : ℝ) := by
  obtain ⟨hℓ, hℓhalf, ha0, ha1, hζ, hζone, hsetmargin, hρd⟩ :=
    pinned_palette_loss_bounds hd hg hdg
  have hℓone : (g : ℝ) / 64 < 1 := hℓhalf.trans (by norm_num)
  have hgQ : 0 < g / 8 := div_pos (Rat.cast_pos.mp hg) (by norm_num)
  let M := SamplingBounds.prefixSampleBound (r + 1) (Fintype.card J + 1) (g / 8)
  have hM := fun n hn => SamplingBounds.prefixSampleBound_spec
    (r + 1) (Fintype.card J + 1) 0 hgQ n hn
  simp only [Rat.cast_div, Rat.cast_ofNat] at hM
  intro n hn H L E
  change max (r + 2) M ≤ n at hn
  have hkn : r + 2 ≤ n := (Nat.le_max_left _ _).trans hn
  obtain ⟨δ, hδ, t₀, ht₀⟩ := hM n ((Nat.le_max_right _ _).trans hn)
  obtain ⟨t₁, ht₁⟩ := exists_nat_gt ((r + 1 : ℕ) / ((g : ℝ) / 64) : ℝ)
  obtain ⟨γsrc, θ, hγsrc, hθ, hγε, hcomparison⟩ :=
    exists_source_comparison_parameters E.topError_pos
  let ν := δ * ((g : ℝ) / 64) * (θ * (1 - (g : ℝ) / 64))
  have hν : 0 < ν := mul_pos (mul_pos hδ hℓ) (mul_pos hθ (sub_pos.mpr hℓone))
  obtain ⟨U, hU, hrun⟩ := exists_pinned_host_source_stabilization.{u, v}
    r hr 2 (max t₀ t₁) L (by decide) J E.testSchedule
    (fun a _ => E.tests_pos a) (E.errorSchedule ((g : ℝ) / 64)) (E.errorSchedule_pos hℓ)
    (fun _ _ => γsrc) (fun _ _ => hγsrc) hν hℓ
  obtain ⟨N, hN, hactual⟩ := hrun E.cutoffSchedule 1 (by decide)
  refine ⟨U, hU, cofaceHostError r U ((g : ℝ) / 64), cofaceHostError_pos r hU hℓ, N, hN, ?_⟩
  intro Host instHostFintype instHostDecEq hsize G tests f hf hc hG sets hsets pins hpins
  obtain ⟨S, hfloor, hcomplex, hgood, hcapture, havoid, hdiscard, _, horder, hsource⟩ :=
    hactual Host hsize sets pins hpins (OriginalHost.edgeColour G)
  have hhalf : S.DiscardBudget (1 / 2) := hdiscard.mono hℓhalf.le
  have hbalance := E.good_balance S hℓ hℓone hgood
  have herror := S.cofaceHostError_mul_pow_le hU hℓ.le hcomplex hhalf
  have hclasspos : (0 : ℝ) < Fintype.card S.Index := Nat.cast_pos.mpr S.index_pos
  have hclassloss : (r + 1 : ℕ) / (Fintype.card S.Index : ℝ) ≤ (g : ℝ) / 64 := by
    apply (div_le_iff₀ hclasspos).mpr
    have hbound : (r + 1 : ℕ) / ((g : ℝ) / 64 : ℝ) < Fintype.card S.Index :=
      ht₁.trans_le (Nat.cast_le.mpr ((Nat.le_max_right _ _).trans hfloor))
    have h := (div_lt_iff₀ hℓ).mp hbound
    simpa only [mul_comm] using h.le
  have hsetsize (j : J) : (d + (g : ℝ) / 4 + (g : ℝ) / 64) * Fintype.card Host ≤
      ((sets j).card : ℝ) :=
    (mul_le_mul_of_nonneg_right hsetmargin (Nat.cast_nonneg _)).trans (hsets j)
  obtain ⟨_, hnsize, hfailure⟩ := ht₀ (Fintype.card S.Index)
    ((Nat.le_max_left _ _).trans hfloor)
  have hratio : (ν / (θ * (1 - (g : ℝ) / 64))) / ((g : ℝ) / 64) = δ := by
    unfold ν
    rw [mul_div_cancel_right₀ _ (ne_of_gt (mul_pos hθ (sub_pos.mpr hℓone))),
      mul_div_cancel_right₀ _ (ne_of_gt hℓ)]
  have hbudget : (n : ℝ) ^ 2 / Fintype.card S.Index +
      ((Fintype.card J : ℝ) + 1) * (n : ℝ) ^ (r + 1) *
        ((ν / (θ * (1 - (g : ℝ) / 64))) / ((g : ℝ) / 64) +
          Real.exp (-((g : ℝ) / 8) ^ 2 * (n : ℝ) / 2)) < 1 := by
    rw [hratio]
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, add_zero] using hfailure
  obtain ⟨ι, hdegree, hlinks⟩ := exists_sampled_original_face_palette
    (d := d + (g : ℝ)) (ρ := (g : ℝ) / 64) (κ := (g : ℝ) / 64) (σ := (g : ℝ) / 64) (τ := (g : ℝ) / 64)
    (γsrc := γsrc) (ν := ν) (ε := E.topError) (θ := θ) (γ := (g : ℝ) / 64)
    (a := d + (g : ℝ) / 4) (ζ := (g : ℝ) / 8)
    S G hG f hf hc (E.tests S.alphabet) n sets hℓ.le hℓone hℓ.le hbalance
    hsource hν.le hγε E.topError_pos hθ hcomparison hdiscard hρd herror
    hℓ ha0 ha1 hζ hζone (pinned_palette_density_margin hd hg hdg hclassloss)
    hcapture hsetsize hkn hnsize hbudget
  have heq : d + (g : ℝ) / 4 - (g : ℝ) / 8 = d + (g : ℝ) / 8 := by ring
  rw [heq] at hdegree hlinks
  exact ⟨S, ι, hcomplex, hgood, horder, hcapture, havoid, hhalf, hdegree, hlinks⟩

end SingletonTransfer.Regularity.RankHostGeometry
