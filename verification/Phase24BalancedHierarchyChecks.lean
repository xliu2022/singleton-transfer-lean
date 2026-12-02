module

public import SingletonTransfer.Regularity.BalancedHierarchyEdits
public import SingletonTransfer.Regularity.InitialCompleteHierarchy

/-!
Kernel checks for empty boundaries, approximate sizes that need not obey
integer equitability, uniform hierarchy edits, and actual retained-profile
density after balance has been transported independently of regularity.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase24BalancedHierarchyChecks

open scoped BigOperators
open PartiteComplex ComplexPartition

attribute [local instance] Classical.propDecidable

local instance (n : ℕ) : DecidableEq (Fin n) := fun x y => Classical.propDecidable (x = y)

-- 1. Empty vertex classes are allowed in the approximate-size implication,
-- and the regularity tolerance is not required to be at most one.
example : ApproxEquitableCells (completeLabeling (fun _ : Fin 2 => Fin 0) 2)
    (fun _ => 2) := by
  have h := regularCells_completeLabeling (fun _ : Fin 2 => Fin 0) 2
    (fun _ => 1) (fun _ => 2) (by intros; norm_num)
  exact h.approxEquitableCells (by intros; norm_num) (by intros; norm_num)
    (by intros; norm_num)

-- 2. A 6:3 split of nine boundary points is approximately half-and-half,
-- although its first colour does not have the exact quotient/remainder size.
example : |(6 : ℝ) - 9 / 2| ≤ (1 / 6 : ℝ) * 9 ∧
    6 ≠ equitableTarget 9 2 (0 : Fin 2) := by
  norm_num [equitableTarget]

private def binaryPairs (j : ℕ) : ℕ := if j = 1 then 1 else 2

-- 3. The output error 1/2 need not pay the profile-counting budget 1/4.
-- Nevertheless one tolerance chosen before all vertex classes preserves
-- both profile-volume bounds and exactly two nonempty pair colours.
example : ∃ θ : ℝ, 0 < θ ∧
    ∀ (V : Fin 2 → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
      (P Q : Labeling V 2 binaryPairs),
      RegularCells P (fun _ => 1) (fun _ => 1 / 128) →
      (∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
        θ * Fintype.card (LocalVertices V Y.val)) →
      RegularCells Q (fun _ => 1) (fun _ => 1 / 2) ∧
      ApproxEquitableCells Q (fun _ => 1 / 2) ∧
      (∀ p : Profile (Fin 2) 2 binaryPairs,
        (1 / 4 : ℝ) * Fintype.card (∀ i, V i) ≤ (fiber Q p).card ∧
        ((fiber Q p).card : ℝ) ≤ (3 / 4 : ℝ) * Fintype.card (∀ i, V i) ∧
        (fiber Q p).Nonempty) ∧
      (∀ (p : Profile (Fin 2) 2 binaryPairs)
          (X : ↥(completeFaces (I := Fin 2) 2)), X.val.card = 2 →
        (∀ c : Fin (binaryPairs X.val.card),
          (relation Q (Function.update p X c) X.val).Nonempty) ∧
        (Finset.univ.image (fun c : Fin (binaryPairs X.val.card) =>
          relation Q (Function.update p X c) X.val)).card = 2) := by
  have ha1 : binaryPairs 1 = 1 := by simp [binaryPairs]
  have ha : ∀ j ∈ Finset.Icc 2 2, 0 < binaryPairs j := by
    intro j hj
    have hj2 : j = 2 := by simp only [Finset.mem_Icc] at hj; omega
    subst j
    norm_num [binaryPairs]
  have hcard : Fintype.card (Profile (Fin 2) 2 binaryPairs) = 2 := by
    rw [card_profile_from_two (Fin 2) 2 binaryPairs ha1]
    norm_num [binaryPairs]
  obtain ⟨θ, hθ, h⟩ := exists_balanced_hierarchy_edit_tolerance
    (I := Fin 2) 2 binaryPairs (fun _ => 1) (fun _ => 1 / 128) (fun _ => 1 / 2)
    ha1 ha (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    (σ := 1 / 4) (σ' := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hcard]) (by intros; norm_num [hcard])
  refine ⟨θ, hθ, ?_⟩
  intro V _ _ P Q hreg hedit
  obtain ⟨hQ, happrox, hprofiles, hcolours⟩ := h V P Q hreg hedit
  refine ⟨hQ, happrox, ?_, ?_⟩
  · intro p
    obtain ⟨hlower, hupper, hnonempty⟩ := hprofiles p
    norm_num only [hcard, Nat.cast_ofNat] at hlower hupper
    refine ⟨?_, ?_, hnonempty⟩
    · linarith
    · linarith
  · intro p X hX
    obtain ⟨hne, hsize⟩ := hcolours p X
    exact ⟨hne, by simpa only [binaryPairs, hX, show (2 : ℕ) ≠ 1 by omega, ite_false] using hsize⟩

-- 4. Balanced actual fibers suffice for the density conversion, with no
-- output RegularCells premise or second lower-counting assumption.
example {I : Type} [Fintype I] {V : I → Type}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {s : ℕ} {a : ℕ → ℕ}
    (P : Labeling V s a) (h : BalancedProfiles P (1 / 4))
    (E : Finset (∀ i, V i)) (regular : Profile I s a → Prop)
    (hdense : (3 / 4 : ℝ) * Fintype.card (∀ i, V i) ≤ (E.card : ℝ))
    (hmass : ((Finset.univ.filter fun x : ∀ i, V i =>
      ¬ regular (ofAssignment P x)).card : ℝ) ≤ (3 / 100 : ℝ) * Fintype.card (∀ i, V i)) :
    (13 / 40 : ℝ) ≤ ProfileMass.fraction
      (ProfileMass.retainedProfiles (ofAssignment P) Finset.univ E regular (1 / 8)) := by
  have hout := h.retained_fraction_lower (by norm_num) (by norm_num)
    (τ := 1 / 8) (by norm_num) E regular hdense hmass
  norm_num at hout ⊢
  exact hout

end SingletonTransfer.Regularity.Phase24BalancedHierarchyChecks
