module

public import SingletonTransfer.Regularity.PairHostSourceProgress
public import SingletonTransfer.Regularity.ScheduledPairHostGeometryRepairBound

/-!
# The actual bounded source-success or geometric-progress step

The bounded raw source alternative is applied to the actual source read
from H. Its low branch contains a real regular repaired source. Its high
branch is fed into the actual bounded geometric repair. Thus the one-step
contract used in finite stopping has no geometric-existence oracle.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement WeightedKernel FacePartition

universe u v z

attribute [local instance] Classical.propDecidable

/-- All numerical complexity and class-order bounds precede the actual
host, geometry and original triple source. An actual low branch succeeds;
an actual high branch constructs a new regular geometry with real nesting,
actual fixed-source Step and a strict uniform original-host energy gain. -/
theorem exists_scheduled_source_step_bound
    (c m Mold b : ℕ) (hc : 0 < c) (hm : 0 < m) (hMold : 0 < Mold)
    (q : ℕ → ℕ → ℕ) (hq : ∀ M t, 0 < q M t)
    (η : ℕ → ℕ → ℝ) (hη : ∀ M t, 0 < η M t)
    (γ : ℕ → ℕ → ℝ) (hγ : ∀ M t, 0 < γ M t)
    {ν ε ξ : ℝ} (hν : 0 < ν)
    (hε : 0 < ε ∧ ε < 1) (hξ : 0 < ξ) :
    ∃ B : ℕ, 0 < B ∧ ∀ D : ℕ, 0 < D → ∃ N : ℕ, 0 < N ∧
      ∀ (Host : Type v) [Fintype Host] [DecidableEq Host]
        (S : PairHostGeometry.{u, v} Host) (H : Finset Host → Fin c),
        Fintype.card S.Index = m → S.alphabet = Mold →
        Fintype.card S.Outside ≤ b → N ≤ S.order →
        BalancedProfiles S.hierarchy (1 / 2) → 3 ≤ m → S.DiscardBudget (1 / 2) →
        6 * c * ξ + 12 * c / (m : ℝ) ≤ (ν / ((c : ℝ) + 1)) ^ 2 / 72 →
        S.SourceSuccess H (q S.alphabet (Fintype.card S.Index))
          (γ S.alphabet (Fintype.card S.Index)) ν ∨
          ∃ Q : PairHostGeometry.{u, v} Host,
            D ∣ Q.order ∧ m ≤ Fintype.card Q.Index ∧ Q.complexity ≤ B ∧
            Q.Good (q Q.alphabet (Fintype.card Q.Index)) (η Q.alphabet (Fintype.card Q.Index)) (1 / 2) ∧
            SourceProgress H ξ ε ν S Q ∧
            (∀ (C : Type z) (f : Host → C), S.CapturesRoot f → Q.CapturesRoot f) ∧
            ∀ ρ : ℝ, S.DiscardBudget ρ → Q.DiscardBudget (ρ + ε) := by
  obtain ⟨T, hT, Nsource, hNsource, hsource⟩ :=
    exists_rankThree_source_alternative_bound.{0, u} c Mold (q Mold m) m hc hMold (hq Mold m) (hγ Mold m) hν
  obtain ⟨Mnew, _hMnew, U, hU, hrepair⟩ :=
    exists_scheduled_raw_repair_bound.{u, v, z} m Mold T b hm hT q hq η hη hε hξ
  let B := max U (max Mnew (b + m.choose 3 * T ^ 3))
  have hB : 0 < B := hU.trans_le (Nat.le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro D hD
  obtain ⟨Nrepair, hNrepair, hrepair⟩ := hrepair D hD
  refine ⟨max Nsource Nrepair, hNsource.trans_le (Nat.le_max_left _ _), ?_⟩
  intro Host instHost instHostDecEq S H hcard halphabet houtside hn hbalance hm3 hdiscard hbudget
  subst Mold
  have hnSource : Nsource ≤ S.order := (Nat.le_max_left _ _).trans hn
  have hnRepair : Nrepair ≤ S.order := (Nat.le_max_right _ _).trans hn
  obtain ⟨A, hcapture, hA, hchoice⟩ :=
    hsource S.Index (Nat.le_of_eq hcard) S.order hnSource S.Vertex S.class_card
      S.hierarchy hbalance (S.tripleSource H)
  rcases hchoice with hhigh | hlow
  · obtain ⟨Q, hQalphabet, hdiv, hindex, hcomplex, hgood, hnested, hroot, hdiscardQ, hsourceQ⟩ :=
      hrepair Host S hcard rfl houtside hnRepair A hA
    obtain ⟨hstep, hgain⟩ := hsourceQ c H
    have hgainValue :
        ((ν / ((c : ℝ) + 1)) ^ 2 * (2 / 9 : ℝ) * (1 - (1 / 2 : ℝ)) ^ 3) / 2 =
          (ν / ((c : ℝ) + 1)) ^ 2 / 72 := by ring
    have hbudget' : 6 * c * ξ + 12 * c / (m : ℝ) ≤
        ((ν / ((c : ℝ) + 1)) ^ 2 * (2 / 9 : ℝ) * (1 - (1 / 2 : ℝ)) ^ 3) / 2 := by
      rw [hgainValue]
      exact hbudget
    have hstrict := hgain (1 / 2) (ν / ((c : ℝ) + 1)) hm3 S.host_card_pos
      (by norm_num) hdiscard hhigh hbudget'
    refine Or.inr ⟨Q, hdiv, hindex, hcomplex, ?_, ?_, hroot, hdiscardQ⟩
    · simpa only [hQalphabet] using hgood
    · refine ⟨A, hcapture, ?_, hnested, ?_⟩
      · simpa only [hcard] using hstep hcapture
      · simpa only [hgainValue] using hstrict
  · apply Or.inl
    simpa only [SourceSuccess, hcard] using hlow

end SingletonTransfer.Regularity.PairHostGeometry
