module

public import SingletonTransfer.Cherry.K5PairSystem

/-! Colour fractions are well defined on unordered pairs of indices. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open K5Averaging Palette WeightedKernel Finset

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} [DecidableEq I] {X : Type v} [Fintype X]

def pairEndpoints (p : Face 2 I) : I × I :=
  let h := Finset.card_eq_two.mp p.property
  (h.choose, h.choose_spec.choose)

theorem pairEndpoints_spec (p : Face 2 I) :
    (pairEndpoints p).1 ≠ (pairEndpoints p).2 ∧
      p.val = {(pairEndpoints p).1, (pairEndpoints p).2} := by
  exact (Finset.card_eq_two.mp p.property).choose_spec.choose_spec

def pairFraction (μ : X → ℝ) (colour : Colouring I X) (p : Face 2 I) : ℝ :=
  event μ (fun x => colour (pairEndpoints p).1 (pairEndpoints p).2 x = true)

theorem pairFraction_mem {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    (colour : Colouring I X) (p : Face 2 I) : pairFraction μ colour p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨event_nonneg hμ.1 _, event_le_one hμ _⟩

theorem pairFraction_eq (μ : X → ℝ) {colour : Colouring I X}
    (hcolour : SymmetricColouring colour) (p : Face 2 I) (i j : I)
    (hp : p.val = {i,j}) : pairFraction μ colour p = event μ (fun x => colour i j x = true) := by
  have hs := pairEndpoints_spec p
  have he : ({(pairEndpoints p).1, (pairEndpoints p).2} : Finset I) = {i,j} := hs.2.symm.trans hp
  have hi : (pairEndpoints p).1 = i ∨ (pairEndpoints p).1 = j := by
    simpa only [mem_insert, mem_singleton] using
      (show (pairEndpoints p).1 ∈ ({i,j} : Finset I) by rw [← he]; simp)
  have hj : (pairEndpoints p).2 = i ∨ (pairEndpoints p).2 = j := by
    simpa only [mem_insert, mem_singleton] using
      (show (pairEndpoints p).2 ∈ ({i,j} : Finset I) by rw [← he]; simp)
  unfold pairFraction
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact (hs.1 (hi.trans hj.symm)).elim
  · rw [hi, hj]
  · rw [hi, hj]
    apply event_congr
    intro x
    rw [hcolour j i x]
  · exact (hs.1 (hi.trans hj.symm)).elim

theorem event_false_eq_one_sub_true {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    (colour : X → Bool) :
    event μ (fun x => colour x = false) = 1-event μ (fun x => colour x = true) := by
  have he : event μ (fun x => colour x = false) + event μ (fun x => colour x = true) = 1 := by
    rw [event, event, ← mean_add]
    calc
      _ = mean μ (fun _ => (1 : ℝ)) := by
        apply congrArg (mean μ)
        funext x
        cases colour x <;> simp
      _ = 1 := mean_const hμ 1
  linarith only [he]

theorem pairFraction_colour {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    {colour : Colouring I X} (hcolour : SymmetricColouring colour)
    (p : Face 2 I) (i j : I) (hp : p.val = {i,j}) (c : Bool) :
    event μ (fun x => colour i j x = c) =
      if c then pairFraction μ colour p else 1-pairFraction μ colour p := by
  rw [pairFraction_eq μ hcolour p i j hp]
  cases c
  · simpa only [Bool.false_eq_true, ite_false] using event_false_eq_one_sub_true hμ (colour i j)
  · simp only [ite_true]

theorem pairFraction_opposite {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    {colour : Colouring I X} (hcolour : SymmetricColouring colour)
    (p : Face 2 I) (i j : I) (hp : p.val = {i,j}) (c : Bool) :
    event μ (fun x => colour i j x = !c) =
      if c then 1-pairFraction μ colour p else pairFraction μ colour p := by
  rw [pairFraction_colour hμ hcolour p i j hp (!c)]
  cases c <;> simp

end SingletonTransfer.Cherry.PairSystem
