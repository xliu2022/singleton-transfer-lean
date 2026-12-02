module

public import SingletonTransfer.Constructions.LinearBoxHitter
public import Mathlib.Logic.Encodable.Pi

/-! An executable bounded search for the proved linear box hitter. -/

@[expose] public section

namespace SingletonTransfer.LinearBoxHitter

instance decidableIsHitter {s n : ℕ} (f : ℕ) (R : Finset (Fin s → Fin n)) :
    Decidable (IsHitter f R) := by
  unfold IsHitter LargeBox agreement
  infer_instance

def candidates (s f : ℕ) : Finset (Finset (Fin s → Fin (hitterOrder s f))) :=
  Finset.univ.filter (IsHitter f)

@[simp] theorem mem_candidates (s f : ℕ) (R : Finset (Fin s → Fin (hitterOrder s f))) :
    R ∈ candidates s f ↔ IsHitter f R := by simp [candidates]

theorem candidates_nonempty {s f : ℕ} (hs : 0 < s) (hf : 0 < f) :
    (candidates s f).Nonempty := by
  obtain ⟨R,hR⟩ := exists_hitter_at_explicit_order hs hf
  exact ⟨R, (mem_candidates s f R).mpr hR⟩

/-- Finite minimum under an explicit natural-number encoding. Its proof
of nonemptiness is erased by evaluation. -/
def effectiveHitter (s f : ℕ) (hs : 0 < s) (hf : 0 < f) :
    Finset (Fin s → Fin (hitterOrder s f)) := by
  let : LinearOrder (Finset (Fin s → Fin (hitterOrder s f))) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact (candidates s f).min' (candidates_nonempty hs hf)

theorem effectiveHitter_spec (s f : ℕ) (hs : 0 < s) (hf : 0 < f) :
    IsHitter f (effectiveHitter s f hs hf) := by
  let : LinearOrder (Finset (Fin s → Fin (hitterOrder s f))) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact (mem_candidates s f _).mp (Finset.min'_mem _ (candidates_nonempty hs hf))

end SingletonTransfer.LinearBoxHitter
