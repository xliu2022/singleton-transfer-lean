module

public import SingletonTransfer.Regularity.PinnedCountingSample
public import SingletonTransfer.Regularity.PinnedManuscriptSamplingBudget

/-! # Pinned extraction at every sample order allowed in the manuscript -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition Reduced.Sampling TestSystem

universe u v

attribute [local instance] Classical.propDecidable

theorem exists_pinned_counting_sample_at_manuscript_order
    (r : ℕ) (hr : 1 ≤ r) (J : Type v) [Fintype J]
    {d g : ℝ} (hd : 0 ≤ d) (hg : 0 < g) (hdg : d + g ≤ 1)
    (n : ℕ) (hkn : r + 2 ≤ n)
    (hn : 16 * (r + 1 : ℕ) / g ≤ (n : ℝ))
    (htail : ((n : ℝ) ^ (r + 1) + Fintype.card J + 1) *
      Real.exp (-(g ^ 2 * ((n : ℝ) - (r + 1 : ℕ))) / 32) < 1 / 16)
    (H L : ℕ) (E : FaceRealizationCountingParameters.{u} r H (g / 64)) :
        ∃ U : ℕ, 0 < U ∧ ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 0 < N ∧
          ∀ (Host : Type u) [Fintype Host] [DecidableEq Host],
            N ≤ Fintype.card Host → ∀ G : KGraph (r + 2) Host,
              ∀ tests : TestSystem (r + 2), ∀ f : Fin (r + 2),
                Avoids tests f → CoversOthers tests f → G.TestDense tests (d + g) η →
                ∀ sets : J → Finset Host,
                  (∀ j, (d + g / 2) * Fintype.card Host ≤ ((sets j).card : ℝ)) →
                  ∀ pins : Finset Host, pins.card ≤ L →
                    ∃ S : RankHostGeometry.{u, u} r Host, ∃ ι : Fin n ↪ S.Index,
                      S.complexity ≤ U ∧
                      S.Good (E.tests S.alphabet)
                        (E.errorSchedule (g / 64) S.alphabet (Fintype.card S.Index)) (1 / 2) ∧
                      E.cutoff S.alphabet ≤ S.order ∧
                      (∀ j, S.CapturesSet (sets j)) ∧
                      (∀ i (x : S.Vertex i), S.embedding ⟨i, x⟩ ∉ pins) ∧
                      S.DiscardBudget (1 / 2) ∧
                      ((E.geometryPalette S G).restrictIndices ι).HasMinAverageCodegree
                        (fun K => uniformWeight
                          (FacePalette.indexAlphabet (faceAlphabet r S.alphabet) ι K)) (d + g / 16) ∧
                      ∀ j, (d + g / 16) * n ≤
                        ((Finset.univ.filter fun v : Fin n =>
                          ι v ∈ S.capturedClasses (sets j)).card : ℝ) := by
  obtain ⟨hℓ, hℓhalf, ha0, ha1, hζ, hζone, hsetmargin, hρd⟩ :=
    pinned_manuscript_loss_bounds hd hg hdg
  have hℓone : g / 64 < 1 := hℓhalf.trans (by norm_num)
  obtain ⟨δ, hδ, t₀, ht₀⟩ := pinned_manuscript_sampling_budget
    (r + 1) (Fintype.card J) n (by omega) hg hn htail
  obtain ⟨t₁, ht₁⟩ := exists_nat_gt ((r + 1 : ℕ) / (g / 64) : ℝ)
  obtain ⟨γsrc, θ, hγsrc, hθ, hγε, hcomparison⟩ :=
    exists_source_comparison_parameters E.topError_pos
  let ν := δ * (g / 64) * (θ * (1 - g / 64))
  have hν : 0 < ν := mul_pos (mul_pos hδ hℓ) (mul_pos hθ (sub_pos.mpr hℓone))
  obtain ⟨U, hU, hrun⟩ := exists_pinned_host_source_stabilization.{u, v}
    r hr 2 (max t₀ t₁) L (by decide) J E.testSchedule
    (fun a _ => E.tests_pos a) (E.errorSchedule (g / 64)) (E.errorSchedule_pos hℓ)
    (fun _ _ => γsrc) (fun _ _ => hγsrc) hν hℓ
  obtain ⟨N, hN, hactual⟩ := hrun E.cutoffSchedule 1 (by decide)
  refine ⟨U, hU, cofaceHostError r U (g / 64), cofaceHostError_pos r hU hℓ, N, hN, ?_⟩
  intro Host instHostFintype instHostDecEq hsize G tests f hf hc hG sets hsets pins hpins
  obtain ⟨S, hfloor, hcomplex, hgood, hcapture, havoid, hdiscard, _, horder, hsource⟩ :=
    hactual Host hsize sets pins hpins (OriginalHost.edgeColour G)
  have hhalf : S.DiscardBudget (1 / 2) := hdiscard.mono hℓhalf.le
  have hbalance := E.good_balance S hℓ hℓone hgood
  have herror := S.cofaceHostError_mul_pow_le hU hℓ.le hcomplex hhalf
  have hclasspos : (0 : ℝ) < Fintype.card S.Index := Nat.cast_pos.mpr S.index_pos
  have hclassloss : (r + 1 : ℕ) / (Fintype.card S.Index : ℝ) ≤ g / 64 := by
    apply (div_le_iff₀ hclasspos).mpr
    have hbound : (r + 1 : ℕ) / (g / 64 : ℝ) < Fintype.card S.Index :=
      ht₁.trans_le (Nat.cast_le.mpr ((Nat.le_max_right _ _).trans hfloor))
    have h := (div_lt_iff₀ hℓ).mp hbound
    simpa only [mul_comm] using h.le
  have hsetsize (j : J) : (d + 7 * g / 16 + g / 64) * Fintype.card Host ≤
      ((sets j).card : ℝ) :=
    (mul_le_mul_of_nonneg_right hsetmargin (Nat.cast_nonneg _)).trans (hsets j)
  obtain ⟨_, hnsize, hfailure⟩ := ht₀ (Fintype.card S.Index)
    ((Nat.le_max_left _ _).trans hfloor)
  have hratio : (ν / (θ * (1 - g / 64))) / (g / 64) = δ := by
    unfold ν
    rw [mul_div_cancel_right₀ _ (ne_of_gt (mul_pos hθ (sub_pos.mpr hℓone))),
      mul_div_cancel_right₀ _ (ne_of_gt hℓ)]
  have hbudget : (n : ℝ) ^ 2 / Fintype.card S.Index +
      ((Fintype.card J : ℝ) + 1) * (n : ℝ) ^ (r + 1) *
        ((ν / (θ * (1 - g / 64))) / (g / 64) +
          Real.exp (-(3 * g / 8) ^ 2 * (n : ℝ) / 2)) < 1 := by
    rw [hratio]
    exact hfailure
  obtain ⟨ι, hdegree, hlinks⟩ := exists_sampled_original_face_palette
    (d := d + g) (ρ := g / 64) (κ := g / 64) (σ := g / 64) (τ := g / 64)
    (γsrc := γsrc) (ν := ν) (ε := E.topError) (θ := θ) (γ := g / 64)
    (a := d + 7 * g / 16) (ζ := 3 * g / 8)
    S G hG f hf hc (E.tests S.alphabet) n sets hℓ.le hℓone hℓ.le hbalance
    hsource hν.le hγε E.topError_pos hθ hcomparison hdiscard hρd herror
    hℓ ha0 ha1 hζ hζone (pinned_manuscript_density_margin hd hg hdg hclassloss)
    hcapture hsetsize hkn hnsize hbudget
  have heq : d + 7 * g / 16 - 3 * g / 8 = d + g / 16 := by ring
  rw [heq] at hdegree hlinks
  exact ⟨S, ι, hcomplex, hgood, horder, hcapture, havoid, hhalf, hdegree, hlinks⟩

end SingletonTransfer.Regularity.RankHostGeometry
