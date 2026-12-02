module

public import SingletonTransfer.Palette.DirectedManuscriptConcentration
public import SingletonTransfer.Palette.DirectedCliqueMarginals
public import SingletonTransfer.Palette.GuardedCoreSelection

/-! # The directed product lemma with the manuscript's complete finite scope

The deficit `r` is arbitrary in its stated interval, and the theorem applies
to every `n` satisfying the nine displayed order inequalities. No additional
asymptotic order cutoff or capacity condition is imposed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z
variable {κ : Type u} [Nonempty κ] {C : κ → Type v}
  [∀ a, Fintype (C a)] [∀ a, Nonempty (C a)]

theorem directed_guarded_selector_manuscript
    (F : ∀ a, Palette 3 (C a)) {q h n : ℕ} (hh : 3 ≤ h) {r : ℝ}
    (hr : 0 < r) (hqr : (q : ℝ) * r < 1) (hrr : r < directedManuscriptRadius h)
    (Horder : DirectedManuscriptOrderConditions h n r)
    (hF : ∀ a, (F a).Rainbow) (horder : ∀ a, Fintype.card (C a) ≤ h)
    (t : ℕ) [Nonempty (Fin t)]
    (V : Fin t → Type w) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (W : Fin t → Type z) [∀ i, Fintype (W i)]
    (E : ∀ i, Palette 3 (V i)) (B : ∀ i, Palette 3 (W i))
    (g : ∀ i, Fin n ↪ V i)
    (hE : ∀ i, (E i).Rainbow)
    (hguard : ∀ i, (E i).GuardCompletionAtLeast (g i) ((1 - r) * n))
    (hcore : ∀ i, Nonempty (Embedding ((B i).blowup (q.choose 2 + 1)) (E i)))
    (hH : Nonempty (JoinPartition F (pi E) (Fin q))) :
    ∃ j, Nonempty (JoinPartition F (B j) (Fin q)) := by
  classical
  have hh1 : 1 ≤ h := by omega
  let η := directedManuscriptEta h
  let T := directedManuscriptLength h
  let ε := directedManuscriptEpsilon n
  have hn12 := Horder.order_large hr hrr
  have hnpos : 0 < n := by omega
  let instX : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  have hη : 0 < η := directedManuscriptEta_pos hh1
  have hT2 : 2 * h ≤ T := directedManuscriptLength_ge hh1
  have hT3 : 3 ≤ T := by omega
  have hr16 : r ≤ 1 / 16 := (directedManuscriptRadius_bounds hrr).2.2.1.le
  have hε : 0 ≤ ε := (Horder.epsilon_pos hr hrr).le
  have herr : error (Fin 1) (Fin n) ≤ ε := by
    simp only [error, denominator, Fintype.card_fin, Nat.cast_one, ε,
      directedManuscriptEpsilon, le_refl]
  have hsmall : (h : ℝ) * (8 * (107 * η) + 136 * r) < 1 / 2 := by
    have hrη := (directedManuscriptRadius_bounds hrr).1
    change r < η / 20000 at hrη
    have hlocal : 8 * (107 * η) + 136 * r ≤ 857 * η := by linarith only [hrη, hη]
    have hhR : 0 < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    have he : (h : ℝ) * η = 1 / 2 ^ 20 := by
      dsimp only [η, directedManuscriptEta, shadowSelectorEta]
      field_simp
    have hm := mul_le_mul_of_nonneg_left hlocal hhR.le
    nlinarith only [hm, he]
  let Q (i : Fin t) := (E i).clone (g i)
  have hQ (i : Fin t) : (Q i).HasMinCodegree ((1 - r) * Fintype.card (Fin n)) := by
    simpa only [Fintype.card_fin] using (hguard i).restricted (g i).injective
  have hQR (i : Fin t) : (Q i).Rainbow := (hE i).clone (g i)
  have hclique : 6 * (T : ℝ) * (T.choose 3 : ℝ) *
      (r + 1 / Fintype.card (Fin n)) < 1 := by
    simpa only [Fintype.card_fin] using Horder.clique
  have hlaws (i : Fin t) := exists_directed_complete_marginals (Q i) (hQR i) hr.le (hQ i)
    (by simpa only [Fintype.card_fin] using hnpos) T hT3 hclique
  choose ν hν hcomplete hmarg using hlaws
  obtain ⟨H⟩ := hH
  let G : JoinPartition F (pi Q) (Fin q) := H.comap
    (guardedProductEmbedding E (fun i => (g i : Fin n → V i)) (fun i => (g i).injective))
  let χ := H.guardColor (fun i => (g i : Fin n → V i))
  let a₀ : κ := Classical.choice inferInstance
  have hdata : mass (piWeight (fun _ : Fin t => uniformWeight (Fin n))) (RootPartition.data χ) ≤ η := by
    have hd := G.data_mass_mul_le_of_complete_marginals Q (hF a₀) (horder a₀)
      hν hcomplete (by
        intro i p x
        convert hmarg i p x using 1
        apply Finset.sum_congr rfl
        intro z _
        split_ifs <;> rfl)
    change (T : ℝ) * mass (piWeight (fun _ : Fin t => uniformWeight (Fin n)))
      (RootPartition.data χ) ≤ (h : ℝ) - 1 at hd
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    apply (mul_le_mul_iff_right₀ hTpos).mp
    have he : (T : ℝ) * η = (h : ℝ) + η := directedManuscriptLength_mul_eta hh1
    linarith only [hd, he, hη]
  have Hn : DirectedManuscriptOrderConditions h (Fintype.card (Fin n)) r := by
    simpa only [Fintype.card_fin] using Horder
  obtain ⟨j, L, hexc, hlarge, hdisj⟩ := directed_manuscript_root_concentration hh hr hrr hqr
    Hn Q χ hQR hQ
    (fun l => H.guardFiber_independent (fun i => (g i : Fin n → V i)) l) hdata
  obtain ⟨core⟩ := hcore j
  refine ⟨j, H.exists_core_partition_of_regular_coordinate
    (fun i => (g i : Fin n → V i)) (fun i => (g i).injective) hE hr hr16 hε
    Horder.cross_error (fun i => by simpa only [Fintype.card_fin] using hguard i)
    (fun _ => by simp only [Fintype.card_fin]; omega) (fun _ => herr) ?_ hqr
    j L (RootPartition.largeSection χ (uniformWeight (Fin n)) j) hlarge ?_ hdisj hexc
    hν (fun i t ht => (hcomplete i t ht).2) (by
      intro i p x
      convert hmarg i p x using 1
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> rfl) hF horder hT2 hsmall (B j) core⟩
  · have hεr : ε ≤ r := Horder.cross_error.trans (by
      have hm := mul_le_mul_of_nonneg_right hr16 hr.le
      nlinarith only [hm])
    have hs := pow_le_pow_left₀ hε hεr 2
    apply (div_le_iff₀ (show 0 < 8 * r by positivity)).mpr
    nlinarith only [hs, sq_nonneg r]
  · intro l _ a ha
    rw [H.guardRootMass_at_guard]
    exact (mem_filter.mp ha).2

end SingletonTransfer.Palette
