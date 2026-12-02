module

public import SingletonTransfer.Regularity.RankHostSourceProgress
public import SingletonTransfer.Regularity.RankHostGeometryConfiguration
public import SingletonTransfer.Regularity.GeometricRepairSchedule
public import SingletonTransfer.Regularity.ComputableFiniteSchedules

/-!
# Finite stopping assembled from bounded actual rank-source steps

This is the induction assembly interface. Its premise explicitly requires
the bounded actual source-success or geometric-repair construction at the
current rank. The finite configuration recovers the full normalized
alphabet. A finite forward complexity bound precedes every terminal order
request; a backwards divisor schedule then guarantees that request even
when the actual iteration succeeds early.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition VertexRefinement GeometricRepairSchedule

universe u v z

attribute [local instance] Classical.propDecidable

/-- The precise bounded actual step discharged by the lower-rank
constructor in the induction. All bounds precede the actual host and
geometry. The high branch includes real source and geometric progress. -/
def SourceStepBoundsWith (r c : ℕ) (q : (ℕ → ℕ) → ℕ → ℕ)
    (δ : (ℕ → ℕ) → ℕ → ℕ → ℝ) (γ : (ℕ → ℕ) → ℕ → ℝ) (ν ξ ε : ℝ)
    (next : (Fin (r+2) → ℕ) → ℕ) : Prop :=
  ∀ z : Fin (r + 2) → ℕ, 0 < next z ∧
    ∀ D : ℕ, 0 < D → ∃ N : ℕ, 0 < N ∧
      ∀ (Host : Type v) [Fintype Host] [DecidableEq Host]
        (S : RankHostGeometry.{u, v} r Host) (H : Finset Host → Fin c),
        S.configuration = z → N ≤ S.order → BalancedProfiles S.hierarchy (1 / 2) →
        2 * (r + 2).choose 2 ≤ Fintype.card S.Index → S.DiscardBudget (1 / 2) →
        2 * c * (((r + 2 : ℕ) : ℝ) * ξ +
          ((r + 2).choose 2 : ℝ) / (Fintype.card S.Index : ℝ)) ≤
            rankRepairedGain (r + 2) c ν →
        S.SourceSuccess H (q S.alphabet (Fintype.card S.Index))
          (γ S.alphabet (Fintype.card S.Index)) ν ∨
          ∃ Q : RankHostGeometry.{u, v} r Host,
            D ∣ Q.order ∧ Fintype.card S.Index ≤ Fintype.card Q.Index ∧ Q.complexity ≤ next z ∧
            Q.Good (q Q.alphabet (Fintype.card Q.Index))
              (δ Q.alphabet (Fintype.card Q.Index)) (1 / 2) ∧
            SourceProgress H ξ ε ν S Q ∧
            (∀ (C : Type z) (f : Host → C), S.CapturesRoot f → Q.CapturesRoot f) ∧
            ∀ ρ : ℝ, S.DiscardBudget ρ → Q.DiscardBudget (ρ + ε)

/-- The executable finite forward configuration envelope. -/
def sourceForwardComplexity (r : ℕ) (next : (Fin (r+2) → ℕ) → ℕ) (t L : ℕ) : ℕ :=
  max 1 (computableComplexityBound (fun _ => next) t L)

/-- Once the actual bounded step has been proved, finite stopping gives
one real successful geometry. The class order meets an arbitrary final
configuration request even at an early stop, and the full reachable
chain records actual embeddings and fixed-original-source energy Steps. -/
theorem source_stabilization_from_given_bounds
    (r c m₀ L t : ℕ)
    (q : (ℕ → ℕ) → ℕ → ℕ) (δ : (ℕ → ℕ) → ℕ → ℕ → ℝ)
    (γ : (ℕ → ℕ) → ℕ → ℝ)
    {ν ξ ε α : ℝ} (next : (Fin (r+2) → ℕ) → ℕ)
    (hsteps : SourceStepBoundsWith.{u, v, z} r c q δ γ ν ξ ε next)
    (hm₀ : 2 * (r + 2).choose 2 ≤ m₀)
    (hε : 0 ≤ ε) (hα : α ≤ 1 / 4) (hsum : (L : ℝ) * ε < α)
    (hbudget : ∀ m : ℕ, m₀ ≤ m →
      2 * c * (((r + 2 : ℕ) : ℝ) * ξ + ((r + 2).choose 2 : ℝ) / (m : ℝ)) ≤
        rankRepairedGain (r + 2) c ν)
    (hcap : (c : ℝ) < rankRepairedGain (r + 2) c ν * L) :
    let U := sourceForwardComplexity r next t L
    0 < U ∧ ∀ K : (Fin (r + 2) → ℕ) → ℕ,
      ∀ d : ℕ, 0 < d → ∃ N : ℕ, 0 < N ∧
      ∀ (Host : Type v) [Fintype Host] [DecidableEq Host]
        (C : Type z) (f : Host → C) (H : Finset Host → Fin c)
        (S₀ : RankHostGeometry.{u, v} r Host),
        S₀.Good (q S₀.alphabet (Fintype.card S₀.Index))
          (δ S₀.alphabet (Fintype.card S₀.Index)) (1 / 2) →
        m₀ ≤ Fintype.card S₀.Index → S₀.CapturesRoot f → S₀.DiscardBudget α →
        d ∣ S₀.order → S₀.complexity ≤ t → N ≤ S₀.order →
        ∃ i : ℕ, i < L ∧ ∃ S : RankHostGeometry.{u, v} r Host,
          Relation.ReflTransGen
            (IndexedStep (SourceIterationInv q δ f m₀ d α ε)
              (fun _ => SourceProgress H ξ ε ν)) (0, S₀) (i, S) ∧
          SourceIterationInv q δ f m₀ d α ε i S ∧
          S.SourceSuccess H (q S.alphabet (Fintype.card S.Index))
            (γ S.alphabet (Fintype.card S.Index)) ν ∧
          K S.configuration ≤ S.order ∧ S.complexity ≤ U := by
  classical
  dsimp only [sourceForwardComplexity]
  rw [computableComplexityBound_eq]
  have hnext := fun z => (hsteps z).2
  have hcutparams (a : Fin (r + 2) → ℕ) (D : ℕ) :=
    hnext a (max 1 D) (lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _))
  choose cutoff hcutpos hconstruct using hcutparams
  let step : ℕ → (Fin (r + 2) → ℕ) → ℕ := fun _ => next
  let B := complexityBound step t
  refine ⟨lt_of_lt_of_le (by decide) (Nat.le_max_left _ _), ?_⟩
  intro K d hd
  let cut : ℕ → (Fin (r + 2) → ℕ) → ℕ → ℕ :=
    fun _ a D => max (cutoff a (d * D)) (K a)
  let terminal : ℕ → (Fin (r + 2) → ℕ) → ℕ := fun _ _ => 1
  let N := requiredOrder B cut terminal 1 L 0
  refine ⟨N, requiredOrder_pos B cut terminal 1 L 0, ?_⟩
  intro Host instHost instHostDecEq C f H S₀ hS₀good hS₀index hS₀root hS₀discard
    hS₀div hS₀complex hS₀order
  let Inv : ℕ → RankHostGeometry.{u, v} r Host → Prop :=
    SourceIterationInv q δ f m₀ d α ε
  let Success : ℕ → RankHostGeometry.{u, v} r Host → Prop :=
    fun _ S => S.SourceSuccess H (q S.alphabet (Fintype.card S.Index))
      (γ S.alphabet (Fintype.card S.Index)) ν ∧ K S.configuration ≤ S.order
  let Next : ℕ → RankHostGeometry.{u, v} r Host → RankHostGeometry.{u, v} r Host → Prop :=
    fun _ => SourceProgress H ξ ε ν
  have hstep : ∀ i, i < L → ∀ S : RankHostGeometry.{u, v} r Host,
      Inv i S → ∀ D, 0 < D → cut i S.configuration D ≤ S.order →
      Success i S ∨ ∃ Q, Inv (i + 1) Q ∧ Next i S Q ∧
        0 < Q.order ∧ D ∣ Q.order ∧ ∀ j, Q.configuration j ≤ step i S.configuration := by
    intro i hi S hS D hD hn
    have hDD : 0 < d * D := Nat.mul_pos hd hD
    have hDDmax : max 1 (d * D) = d * D := max_eq_right hDD
    have hhalf := hS.discard_half hε hα hsum (Nat.le_of_lt hi)
    have hbalance : BalancedProfiles S.hierarchy (1 / 2) := hS.1.2.2.2.1
    have hnStep : cutoff S.configuration (d * D) ≤ S.order :=
      (Nat.le_max_left _ _).trans hn
    have hnFinal : K S.configuration ≤ S.order := (Nat.le_max_right _ _).trans hn
    rcases hconstruct S.configuration (d * D) Host S H rfl hnStep hbalance
      (hm₀.trans hS.2.1) hhalf (hbudget _ hS.2.1) with hgood |
      ⟨Q, hQdiv, hQindex, hQcomplex, hQgood, hprogress, hroot, hdiscard⟩
    · exact Or.inl ⟨hgood, hnFinal⟩
    · have hQdiv' : d * D ∣ Q.order := by simpa only [hDDmax] using hQdiv
      have hInv : Inv (i + 1) Q := by
        refine ⟨hQgood, hS.2.1.trans hQindex, hroot C f hS.2.2.1, ?_, ?_⟩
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
      (fun S : RankHostGeometry.{u, v} r Host => S.configuration) (fun S => S.order)
      (fun S => (S.toState H).energy (hostEdgeWeight (r + 2))) Inv Success Next
      step cut terminal 1 (by decide) t L hstep (rankRepairedGain (r + 2) c ν) c
      (fun _ _ S _ => S.energy_mem_Icc H)
      (fun _ _ _ _ _ _ h => h.energy_le) hcap S₀ hInv₀
      (S₀.configuration_le_of_complexity_le hS₀complex) hS₀order
  exact ⟨i, hi, S, hreach, hInv, hsuccess.1, hsuccess.2,
    (S.complexity_le_of_configuration_le hcomplex).trans (Nat.le_max_right _ _)⟩

end SingletonTransfer.Regularity.RankHostGeometry
