module

public import SingletonTransfer.Hypergraph.ManuscriptRootConcentration
public import SingletonTransfer.Hypergraph.ManuscriptRootOrderConditions
public import SingletonTransfer.Hypergraph.ExactFiniteProductClosure
public import SingletonTransfer.Hypergraph.ProductIndependentMass

/-! # Lemma 4.16 for every order in the manuscript's explicit finite list -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open WeightedKernel Reduced.Sampling InjectionChannel Palette

universe u

theorem manuscript_root_concentration_finite (m q h : ℕ)
    (hkh : m + 3 ≤ h) (hq : generalFaceSelectorBound (m + 3) h ≤ q)
    (X : Type u) [Fintype X] [DecidableEq X] (t : ℕ) [Nonempty (Fin t)]
    (H : ManuscriptRootOrderConditions m (Fintype.card X) (directedGuardDeficit q))
    (G : Fin t → KGraph (m + 3) X) (χ : (Fin t → X) → Option (Fin q))
    (hG : ∀ i, (G i).HasMinCodegree ((1 - directedGuardDeficit q) * Fintype.card X))
    (hχ : ∀ l, (pi G).Independent (RootPartition.fiber χ l))
    (hdata : mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.data χ) ≤
      manuscriptRootEta h) :
    ∃ (j : Fin t) (L : Finset (Fin q)),
      ((Lᶜ).card : ℝ) * directedGuardDeficit q <
        104 * manuscriptRootEta h + 2 * directedGuardDeficit q ^ 2 ∧
      (∀ l ∈ L, 9 * directedGuardDeficit q / 10 < mass (uniformWeight X)
        (RootPartition.largeSection χ (uniformWeight X) j l)) ∧
      ∀ l l', l ≠ l' → Disjoint (RootPartition.largeSection χ (uniformWeight X) j l)
        (RootPartition.largeSection χ (uniformWeight X) j l') := by
  obtain ⟨S, _, _, _, _⟩ := general_face_selector_scalars (by omega) hkh hq
  let r := directedGuardDeficit q
  let ξ := r ^ 3
  let ν := manuscriptRootNu m (Fintype.card X)
  have hr : 0 < r := S.deficit_pos
  have hrsmall : r < 1 / 8388608 := S.deficit_small
  have hr1 : r ≤ 1 := by linarith only [hrsmall]
  have hrhalf : r ≤ 1 / 2 := by linarith only [hrsmall]
  have hξ : 0 < ξ := pow_pos hr 3
  have hν : 0 ≤ ν := manuscriptRootNu_nonneg _ _
  have hnlarge := H.order
  have hn : 0 < Fintype.card X := by omega
  have hm : m + 1 < Fintype.card X := by omega
  let instX : Nonempty X := Fintype.card_pos_iff.mp hn
  have hμ : IsProbabilityWeight (uniformWeight X) := isProbabilityWeight_uniformWeight
  have herr : ∀ j ≤ m + 1, error (Fin j) X ≤ ν := H.injection_error rfl
  have hpow : (r / 4) ^ (m + 1) ≤ r ^ (m + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hr]) _
  have hs (l : Fin q) : mass (piWeight (fun _ : Fin t => uniformWeight X))
      (RootPartition.fiber χ l) ≤ r + r ^ 2 / 100 := by
    apply (hχ l).product_mass_le_close (by omega) hr hrhalf hν hG (fun _ => hm)
      (fun j hj _ => herr j hj)
    · exact H.heavy_budget.trans (div_le_div_of_nonneg_right hpow (by norm_num))
    · have hh := H.independent_square
      change ν ^ 2 ≤ r ^ (m + 4) / 20000 at hh
      simpa only [Nat.add_assoc] using (show 20000 * ν ^ 2 ≤ r ^ (m + 4) by linarith only [hh])
  have hc (l : Fin q) (hl : r / 2 ≤ mass (piWeight (fun _ : Fin t => uniformWeight X))
      (RootPartition.fiber χ l)) :
      ∃ (i : Fin t) (D : Finset X), mass (uniformWeight X) D ≤ r ∧
        ∀ a, a ∉ D → coordinateMean (fun _ : Fin t => uniformWeight X)
          (indicator (RootPartition.fiber χ l)) i a ≤ ξ := by
    have hlarge : 1024 * (3 * r) ^ 2 ≤ r / 4 := by
      have hh : r ≤ 1 / 36864 := by linarith only [hrsmall]
      have hm' := mul_le_mul_of_nonneg_right hh hr.le
      nlinarith only [hm']
    have hthreshold : manuscriptRootTau ≤ (1 / 64 : ℝ) * ((r / 4) / (3 * r)) ^ (3 / 2 : ℝ) := by
      have he : (r / 4) / (3 * r) = (1 / 12 : ℝ) := by field_simp; ring
      rw [he]
      exact manuscriptRoot_heavy_threshold
    obtain ⟨hpinerror, hpinbudget⟩ := H.pin_budgets
    obtain ⟨i, a, _, hD, hout⟩ := (hχ l).exists_product_closure_cylinder_exact_tail hr
      (by linarith only [hrsmall]) hν manuscriptRootTau_pos hξ
      (by norm_num [manuscriptRootTau]; linarith only [hrsmall]) hG
      (by omega) herr hlarge H.heavy_budget
      (by have hh := H.heavy_square; linarith only [hh]) hthreshold
      ((H.heavy_deletion hr hr1).trans hl) hpinerror
      (by simpa only [show m + 3 - 2 = m + 1 by omega, manuscriptRootNu] using hpinbudget) H.tail
    exact ⟨i, ((G i).neighbors (used a))ᶜ, hD, hout⟩
  have hξerror : ξ ≤ directedClosureError q := by
    have hsmall : r ≤ 1 / 100 := by linarith only [hrsmall]
    have hm' := mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)
    change r ^ 3 ≤ r ^ 2 / 100
    nlinarith only [hm']
  have hη : manuscriptRootEta h ≤ shadowSelectorEta h := S.data_mass
  have hcover : 2 * mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.data χ) +
      (Fintype.card (Fin q) : ℝ) * ξ < 1 / 4 := by
    rw [Fintype.card_fin]
    have hh := S.coverage
    have hm' := mul_le_mul_of_nonneg_left hξerror (Nat.cast_nonneg q)
    linarith only [hh, hη, hdata, hm']
  have hsmall : 4 * ξ < 3 * r / 50 := by
    have hh := S.section_error
    change 4 * directedClosureError q < 3 * r / 50 at hh
    linarith only [hh, hξerror]
  obtain ⟨j, L, hbudget, hlarge, hdisj⟩ := RootPartition.exists_concentrated_root_coordinate χ hμ
    hr (show r ≤ r + r ^ 2 / 100 from le_add_of_nonneg_right (by positivity)) hξ.le
    (by simpa only [Fintype.card_fin, directedClosureError, r] using S.total_capacity)
    (by simpa only [Fintype.card_fin] using S.root_capacity) hs hc hcover hsmall
  refine ⟨j, L, ?_, hlarge, hdisj⟩
  rw [Fintype.card_fin] at hbudget
  have hm' := mul_le_mul_of_nonneg_right S.root_capacity.le (sq_nonneg r)
  have hqξ : (q : ℝ) * ξ ≤ r ^ 2 := by
    change (q : ℝ) * r * r ^ 2 ≤ 1 * r ^ 2 at hm'
    dsimp only [ξ]
    nlinarith only [hm']
  change ((Lᶜ).card : ℝ) * r < 104 * manuscriptRootEta h + 2 * r ^ 2
  linarith only [hbudget, hdata, hqξ]

end SingletonTransfer.KGraph
