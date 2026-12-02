module

public import SingletonTransfer.Regularity.GeometricRepairSchedule

/-! Executable finite-box envelopes and forward recurrences on decidably finite coordinates. -/

@[expose] public section

namespace SingletonTransfer.Regularity

universe u
variable {J : Type u} [Fintype J] [DecidableEq J]

def computableTestScheduleBound (f : (J → ℕ) → ℕ) (s : ℕ) : ℕ :=
  Finset.univ.sup fun a : J → Fin (s+1) => f (fun j => (a j).val)

theorem computableTestScheduleBound_eq (f : (J → ℕ) → ℕ) (s : ℕ) :
    computableTestScheduleBound f s = testScheduleBound f s := by
  unfold computableTestScheduleBound testScheduleBound
  congr 1
  ext a
  simp only [Finset.mem_univ]

def computableScheduledFaceRefinementBound (k : ℕ) (f : (J → ℕ) → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | n+1 => computableScheduledFaceRefinementBound k f t n *
      2^(computableScheduledFaceRefinementBound k f t n ^ k *
        computableTestScheduleBound f (computableScheduledFaceRefinementBound k f t n))

theorem computableScheduledFaceRefinementBound_eq (k : ℕ) (f : (J → ℕ) → ℕ) (t n : ℕ) :
    computableScheduledFaceRefinementBound k f t n = scheduledFaceRefinementBound k f t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [computableScheduledFaceRefinementBound,scheduledFaceRefinementBound,ih,
      computableTestScheduleBound_eq]

def computableComplexityBound (step : ℕ → (J → ℕ) → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | n+1 => max (computableComplexityBound step t n)
      (computableTestScheduleBound (step n) (computableComplexityBound step t n))

theorem computableComplexityBound_eq (step : ℕ → (J → ℕ) → ℕ) (t n : ℕ) :
    computableComplexityBound step t n = GeometricRepairSchedule.complexityBound step t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [computableComplexityBound,GeometricRepairSchedule.complexityBound,ih,
      computableTestScheduleBound_eq]

end SingletonTransfer.Regularity
