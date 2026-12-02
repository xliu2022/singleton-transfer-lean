module

public import SingletonTransfer.Palette.DirectedRootConcentration
public import SingletonTransfer.Palette.DirectedSelectorScalars
public import SingletonTransfer.Palette.DirectedCliqueMarginals
public import SingletonTransfer.Palette.GuardedCoreSelection

/-!
# The directed guarded product selector at the stated polynomial q bound

The order cutoff is fixed before every factor count, guard, and core. All
sections, marginals, kernels, and final labels are constructed from the
literal finite relations and their original ordered completion bounds.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z
variable {κ : Type u} [Nonempty κ] {C : κ → Type v}
  [∀ a, Fintype (C a)] [∀ a, Nonempty (C a)]

theorem exists_directed_guarded_selector_order (F : ∀ a, Palette 3 (C a)) {q h : ℕ}
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q)
    (hF : ∀ a, (F a).Rainbow) (horder : ∀ a, Fintype.card (C a) ≤ h) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (t : ℕ) [Nonempty (Fin t)]
      (V : Fin t → Type w) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
      (W : Fin t → Type z) [∀ i, Fintype (W i)]
      (E : ∀ i, Palette 3 (V i)) (B : ∀ i, Palette 3 (W i))
      (g : ∀ i, Fin n ↪ V i),
      (∀ i, (E i).Rainbow) →
      (∀ i, (E i).GuardCompletionAtLeast (g i) ((1-directedGuardDeficit q)*n)) →
      (∀ i, Nonempty (Embedding ((B i).blowup (q.choose 2+1)) (E i))) →
      Nonempty (JoinPartition F (pi E) (Fin q)) →
      ∃ j, Nonempty (JoinPartition F (B j) (Fin q)) := by
  classical
  let r := directedGuardDeficit q
  let ξ := directedClosureError q
  let η := shadowSelectorEta h
  let T := shadowSelectorLength h
  have S := directed_selector_scalars hh hq
  have hr : 0 < r := S.deficit_pos
  have hr16 : r ≤ 1/16 := S.deficit_sixteenth
  obtain ⟨N₁,hN₁,hconcentrate⟩ := exists_directed_root_concentration_order.{0} q
    hr S.deficit_small S.error_pos S.total_capacity S.coverage S.section_error
  obtain ⟨N₂,_,hN₂large,hN₂error⟩ := exists_uniform_sampling_order 3 (sq_pos_of_pos hr)
  refine ⟨max N₁ N₂,hN₁.trans_le (le_max_left _ _),?_⟩
  intro n hn t instIndex V instVfin instVdec W instWfin E B g hE hguard hcore hH
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hn12 : 12 ≤ n := by have hh' := hN₂large.trans hn₂; norm_num at hh'; exact hh'
  have hnpos : 0 < n := by omega
  let instX : Nonempty (Fin n) := ⟨⟨0,hnpos⟩⟩
  let Q (i : Fin t) := (E i).clone (g i)
  have hQ (i : Fin t) : (Q i).HasMinCodegree ((1-r)*Fintype.card (Fin n)) := by
    simpa only [Fintype.card_fin] using (hguard i).restricted (g i).injective
  have hQR (i : Fin t) : (Q i).Rainbow := (hE i).clone (g i)
  have hsample : 6/(n : ℝ) ≤ r^2 := by
    have hh' := (hN₂error n hn₂).2
    norm_num at hh'
    exact hh'
  have herr : error (Fin 1) (Fin n) ≤ r^2 := by
    have hh' := error_le_two_card_div (X := Fin n)
      (show Fintype.card (Fin 1) < Fintype.card (Fin n) by simp only [Fintype.card_fin]; omega)
      (show 2*Fintype.card (Fin 1) ≤ Fintype.card (Fin n) by simp only [Fintype.card_fin]; omega)
    norm_num only [Fintype.card_fin,Nat.cast_one,mul_one] at hh'
    exact hh'.trans ((div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 6)
      (Nat.cast_nonneg n)).trans hsample)
  have hsq : r^2 ≤ r := by nlinarith only [hr16,hr]
  have hinv : 1/(n : ℝ) ≤ r :=
    (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 6) (Nat.cast_nonneg n)).trans
      (hsample.trans hsq)
  have hclique : 6*(T : ℝ)*(T.choose 3 : ℝ)*(r+1/Fintype.card (Fin n)) < 1 := by
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left (show r+1/(n : ℝ) ≤ 2*r by linarith only [hinv])
      (by positivity : 0 ≤ 6*(T : ℝ)*(T.choose 3 : ℝ))).trans_lt S.clique_budget
  have hlaws (i : Fin t) := exists_directed_complete_marginals (Q i) (hQR i) hr.le (hQ i)
    (by simpa only [Fintype.card_fin] using hnpos) T S.length_three hclique
  choose ν hν hcomplete hmarg using hlaws
  obtain ⟨H⟩ := hH
  let G : JoinPartition F (pi Q) (Fin q) := H.comap
    (guardedProductEmbedding E (fun i => (g i : Fin n → V i)) (fun i => (g i).injective))
  let χ := H.guardColor (fun i => (g i : Fin n → V i))
  let a₀ : κ := Classical.choice inferInstance
  have hdata : mass (piWeight (fun _ : Fin t => uniformWeight (Fin n))) (RootPartition.data χ) ≤ η := by
    have hh' := G.data_mass_mul_le_of_complete_marginals Q (hF a₀) (horder a₀)
      hν hcomplete (by
        intro i p x
        convert hmarg i p x using 1
        apply Finset.sum_congr rfl
        intro z _
        split_ifs <;> rfl)
    change (T : ℝ)*mass (piWeight (fun _ : Fin t => uniformWeight (Fin n)))
      (RootPartition.data χ) ≤ (h : ℝ)-1 at hh'
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by have hh' := S.length_three; omega)
    have hm : mass (piWeight (fun _ : Fin t => uniformWeight (Fin n)))
        (RootPartition.data χ) ≤ ((h : ℝ)-1)/T :=
      (le_div_iff₀ hTpos).mpr (by nlinarith only [hh'])
    exact hm.trans S.data_mass
  obtain ⟨j,L,hexc,hlarge,hdisj⟩ := hconcentrate (Fin n) t
    (by simpa only [Fintype.card_fin] using hn₁) Q χ hQR hQ
    (fun l => H.guardFiber_independent (fun i => (g i : Fin n → V i)) l) hdata
  obtain ⟨core⟩ := hcore j
  refine ⟨j,H.exists_core_partition_of_regular_coordinate
    (fun i => (g i : Fin n → V i)) (fun i => (g i).injective) hE hr hr16
    (sq_nonneg r) (by nlinarith only [sq_nonneg r] : r^2 ≤ 16*r^2)
    (fun i => by simpa only [Fintype.card_fin] using hguard i)
    (fun _ => by simp only [Fintype.card_fin]; omega) (fun _ => herr) ?_ S.root_capacity
    j L (RootPartition.largeSection χ (uniformWeight (Fin n)) j) hlarge ?_ hdisj hexc
    hν (fun i t ht => (hcomplete i t ht).2) (by
      intro i p x
      convert hmarg i p x using 1
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> rfl) hF horder S.length_twice S.data_lift (B j) core⟩
  · apply (div_le_iff₀ (show 0 < 8*r by positivity)).mpr
    have hsq1 : r^2 ≤ 1 := hsq.trans (by linarith only [hr16])
    have hm := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg r)
    nlinarith only [hm,sq_nonneg r]
  · intro l _ a ha
    rw [H.guardRootMass_at_guard]
    exact (mem_filter.mp ha).2

end SingletonTransfer.Palette
