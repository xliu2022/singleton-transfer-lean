module

public import SingletonTransfer.Regularity.ScheduledPairHostSourceStep
public import SingletonTransfer.Regularity.ScheduledPairHostSourceInvariant
public import SingletonTransfer.Regularity.PairHostGeometryConfiguration
public import SingletonTransfer.Regularity.GeometricRepairSchedule

/-!
# Actual source stopping with scheduled errors, tests and terminal orders

The real source alternative and real geometric repair instantiate the
divisibility-aware stopping theorem. No sequence, geometric one-step
oracle, regular triple source or small-gap hypothesis is supplied.
The initial geometry is explicit here; the next module constructs it.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement GeometricRepairSchedule

universe u v z

attribute [local instance] Classical.propDecidable

/-- Uniform actual stopping from a sufficiently large initial pair
geometry. The final class-order divisor is maintained even at an early
successful stop, and every reachable step records a real nested embedding
and an actual fixed-source patch Step. -/
theorem exists_scheduled_source_stabilization_from_geometry
    (c m₀ L t : ℕ) (hc : 0 < c) (hm₀ : 3 ≤ m₀)
    (q : ℕ → ℕ → ℕ) (hq : ∀ M s, 0 < q M s)
    (η : ℕ → ℕ → ℝ) (hη : ∀ M s, 0 < η M s)
    (γ : ℕ → ℕ → ℝ) (hγ : ∀ M s, 0 < γ M s)
    {ν ξ ε α : ℝ} (hν : 0 < ν) (hξ : 0 < ξ)
    (hε : 0 < ε ∧ ε < 1) (hα : α ≤ 1 / 4) (hsum : (L : ℝ) * ε < α)
    (hbudget : ∀ m : ℕ, m₀ ≤ m →
      6 * c * ξ + 12 * c / (m : ℝ) ≤ (ν / ((c : ℝ) + 1)) ^ 2 / 72)
    (hcap : (c : ℝ) < ((ν / ((c : ℝ) + 1)) ^ 2 / 72) * L) :
    ∃ U : ℕ, 0 < U ∧ ∀ K : ℕ → ℕ → ℕ, ∀ d : ℕ, 0 < d → ∃ N : ℕ, 0 < N ∧
      ∀ (Host : Type v) [Fintype Host] [DecidableEq Host]
        (C : Type z) (f : Host → C) (H : Finset Host → Fin c)
        (S₀ : PairHostGeometry.{u, v} Host),
        S₀.Good (q S₀.alphabet (Fintype.card S₀.Index)) (η S₀.alphabet (Fintype.card S₀.Index)) (1 / 2) →
        m₀ ≤ Fintype.card S₀.Index → S₀.CapturesRoot f → S₀.DiscardBudget α →
        d ∣ S₀.order → S₀.complexity ≤ t → N ≤ S₀.order →
        ∃ i : ℕ, i < L ∧ ∃ S : PairHostGeometry.{u, v} Host,
          Relation.ReflTransGen
            (IndexedStep (ScheduledSourceIterationInv q η f m₀ d α ε)
              (fun _ => SourceProgress H ξ ε ν)) (0, S₀) (i, S) ∧
          ScheduledSourceIterationInv q η f m₀ d α ε i S ∧
          S.SourceSuccess H (q S.alphabet (Fintype.card S.Index))
            (γ S.alphabet (Fintype.card S.Index)) ν ∧
          K S.alphabet (Fintype.card S.Index) ≤ S.order ∧ S.complexity ≤ U := by
  classical
  have hparams (a : Fin 3 → ℕ) :=
    exists_scheduled_source_step_bound.{u, v, z}
      c (max 1 (a 0)) (max 1 (a 1)) (a 2) hc
      (lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _))
      (lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _))
      q hq η hη γ hγ hν hε hξ
  choose next hnextpos hnext using hparams
  have hcutparams (a : Fin 3 → ℕ) (D : ℕ) :=
    hnext a (max 1 D) (lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _))
  choose cutoff hcutpos hconstruct using hcutparams
  let step : ℕ → (Fin 3 → ℕ) → ℕ := fun _ => next
  let B := complexityBound step t
  refine ⟨max 1 (B L), lt_of_lt_of_le (by decide) (Nat.le_max_left _ _), ?_⟩
  intro K d hd
  let cut : ℕ → (Fin 3 → ℕ) → ℕ → ℕ :=
    fun _ a D => max (cutoff a (d * D)) (K (max 1 (a 1)) (max 1 (a 0)))
  let terminal : ℕ → (Fin 3 → ℕ) → ℕ := fun _ _ => 1
  let N := requiredOrder B cut terminal 1 L 0
  refine ⟨N, requiredOrder_pos B cut terminal 1 L 0, ?_⟩
  intro Host instHost instHostDecEq C f H S₀ hS₀good hS₀index hS₀root hS₀discard
    hS₀div hS₀complex hS₀order
  let Inv := ScheduledSourceIterationInv q η f m₀ d α ε
  let Success : ℕ → PairHostGeometry.{u, v} Host → Prop :=
    fun _ S => S.SourceSuccess H (q S.alphabet (Fintype.card S.Index))
      (γ S.alphabet (Fintype.card S.Index)) ν ∧
      K S.alphabet (Fintype.card S.Index) ≤ S.order
  let Next : ℕ → PairHostGeometry.{u, v} Host → PairHostGeometry.{u, v} Host → Prop :=
    fun _ => SourceProgress H ξ ε ν
  have hstep : ∀ i, i < L → ∀ S : PairHostGeometry.{u, v} Host,
      Inv i S → ∀ D, 0 < D → cut i S.configuration D ≤ S.order →
      Success i S ∨ ∃ Q, Inv (i + 1) Q ∧ Next i S Q ∧
        0 < Q.order ∧ D ∣ Q.order ∧ ∀ j, Q.configuration j ≤ step i S.configuration := by
    intro i hi S hS D hD hn
    have hDD : 0 < d * D := Nat.mul_pos hd hD
    have hDDmax : max 1 (d * D) = d * D := max_eq_right hDD
    have hindex : Fintype.card S.Index = max 1 (S.configuration 0) :=
      S.max_one_configuration_zero.symm
    have halphabet : S.alphabet = max 1 (S.configuration 1) :=
      S.max_one_configuration_one.symm
    have hm3 : 3 ≤ max 1 (S.configuration 0) := by
      rw [S.max_one_configuration_zero]
      exact hm₀.trans hS.2.1
    have hloss : 6 * c * ξ + 12 * c / ((max 1 (S.configuration 0) : ℕ) : ℝ) ≤
        (ν / ((c : ℝ) + 1)) ^ 2 / 72 := by
      rw [S.max_one_configuration_zero]
      exact hbudget _ hS.2.1
    have hhalf := hS.discard_half hε.1.le hα hsum (Nat.le_of_lt hi)
    have hbalance : BalancedProfiles S.hierarchy (1 / 2) := hS.1.2.2.2.1
    have hnStep : cutoff S.configuration (d * D) ≤ S.order :=
      (Nat.le_max_left _ _).trans hn
    have hnFinal : K S.alphabet (Fintype.card S.Index) ≤ S.order := by
      simpa only [S.max_one_configuration_one, S.max_one_configuration_zero] using
        (Nat.le_max_right (cutoff S.configuration (d * D))
          (K (max 1 (S.configuration 1)) (max 1 (S.configuration 0)))).trans hn
    rcases hconstruct S.configuration (d * D) Host S H hindex halphabet
      (show Fintype.card S.Outside ≤ S.configuration 2 from le_rfl) hnStep
      hbalance hm3 hhalf hloss with hgood |
      ⟨Q, hQdiv, hQindex, hQcomplex, hQgood, hprogress, hroot, hdiscard⟩
    · exact Or.inl ⟨hgood, hnFinal⟩
    · have hQdiv' : d * D ∣ Q.order := by simpa only [hDDmax] using hQdiv
      have hInv : Inv (i + 1) Q := by
        refine ⟨hQgood, ?_, hroot C f hS.2.2.1, ?_, ?_⟩
        · exact hS.2.1.trans (by simpa only [S.max_one_configuration_zero] using hQindex)
        · have hdisc := hdiscard (α + (i : ℝ) * ε) hS.2.2.2.1
          convert hdisc using 1
          push_cast
          ring
        · exact (dvd_mul_right d D).trans hQdiv'
      exact Or.inr ⟨Q, hInv, hprogress, Q.order_pos,
        (dvd_mul_left D d).trans hQdiv', Q.configuration_le_of_complexity_le hQcomplex⟩
  have hInv₀ : Inv 0 S₀ := by
    refine ⟨hS₀good, hS₀index, hS₀root, ?_, hS₀div⟩
    simpa only [Nat.cast_zero, zero_mul, add_zero] using hS₀discard
  obtain ⟨i, hi, S, hreach, hInv, hsuccess, hcomplex⟩ :=
    GeometricRepairSchedule.exists_stopping
      (fun S : PairHostGeometry.{u, v} Host => S.configuration) (fun S => S.order)
      (fun S => (S.toState H).energy (hostEdgeWeight 3)) Inv Success Next
      step cut terminal 1 (by decide) t L hstep
      ((ν / ((c : ℝ) + 1)) ^ 2 / 72) c
      (fun _ _ S _ => S.energy_mem_Icc H)
      (fun _ _ _ _ _ _ h => h.energy_le) hcap S₀ hInv₀
      (S₀.configuration_le_of_complexity_le hS₀complex) hS₀order
  exact ⟨i, hi, S, hreach, hInv, hsuccess.1, hsuccess.2,
    (S.complexity_le_of_configuration_le hcomplex).trans (Nat.le_max_right _ _)⟩

end SingletonTransfer.Regularity.PairHostGeometry
