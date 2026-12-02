module

public import SingletonTransfer.Palette.SharpCollision
public import SingletonTransfer.Palette.Blowup

/-!
# Rainbow cloning with the manuscript's error bound

All data colors are copied L times, and exactly the tuples with distinct
copies are retained. The projection is an actual homomorphism to the original
palette, so every forbidden homomorphism remains forbidden.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v
variable {k L : ℕ} {V : Type u} {W : Type v} [Fintype V]

/-- The L-fold rainbow cloning of an arbitrary palette. -/
noncomputable def rainbowBlowup (P : Palette k V) (L : ℕ) :
    Palette k (V × Fin L) := (P.blowup L).rainbowPart

@[simp] theorem mem_rainbowBlowup {P : Palette k V} {t : Fin k → V × Fin L} :
    t ∈ (P.rainbowBlowup L).tuples ↔
      Prod.fst ∘ t ∈ P.tuples ∧ Function.Injective t := by
  simp [rainbowBlowup]

theorem rainbow_rainbowBlowup (P : Palette k V) (L : ℕ) :
    (P.rainbowBlowup L).Rainbow := rainbowPart_rainbow _

theorem Symmetric.rainbowBlowup {P : Palette k V} (hP : P.Symmetric) :
    (P.rainbowBlowup L).Symmetric := hP.blowup.rainbowPart

/-- Forget the clone label. -/
def rainbowBlowupHom (P : Palette k V) (L : ℕ) : Hom (P.rainbowBlowup L) P where
  toFun := Prod.fst
  map_tuple := fun _ ht => (mem_rainbowBlowup.mp ht).1

theorem HomFree.rainbowBlowup {P : Palette k V} {A : Palette k W}
    (hP : P.HomFree A) : (P.rainbowBlowup L).HomFree A :=
  hP.precomp (rainbowBlowupHom P L)

theorem lagrangian_rainbowBlowup_le (P : Palette k V) (L : ℕ) :
    lagrangian (P.rainbowBlowup L) ≤ lagrangian P :=
  (rainbowBlowupHom P L).lagrangian_le

/-- The exact coefficient in the manuscript's rainbow-cloning inequality. -/
theorem weightedValue_rainbowBlowup_ge (P : Palette k V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) (hL : 0 < L) :
    weightedValue P w - (k.choose 2 : ℝ) / L ≤
      weightedValue (P.rainbowBlowup L) (splitWeight L w) := by
  have hmax : ∀ x ∈ (Set.univ : Set (V × Fin L)), splitWeight L w x ≤ 1 / (L : ℝ) := by
    intro x _
    exact div_le_div_of_nonneg_right (hw.le_one x.1) (Nat.cast_nonneg _)
  have h := weightedValue_rainbowPart_ge_choose (P.blowup L) Set.univ
    (hw.splitWeight hL) (by positivity : 0 ≤ 1 / (L : ℝ)) hmax
    (fun _ _ _ _ _ _ => Set.mem_univ _)
  rw [weightedValue_blowup P w hL] at h
  simpa only [rainbowBlowup, mul_one_div] using h

/-- Rainbow cloning approaches the original Lagrangian on every finite color
type, including the empty one. -/
theorem lagrangian_rainbowBlowup_ge (P : Palette k V) (hL : 0 < L) :
    lagrangian P - (k.choose 2 : ℝ) / L ≤ lagrangian (P.rainbowBlowup L) := by
  cases isEmpty_or_nonempty V with
  | inl hv =>
    let : IsEmpty V := hv
    simp only [lagrangian_of_isEmpty]
    exact sub_nonpos.mpr (by positivity)
  | inr hv =>
    let : Nonempty V := hv
    obtain ⟨w, hw, he⟩ := exists_weightedValue_eq_lagrangian P
    have h := weightedValue_rainbowBlowup_ge P hw hL
    rw [he] at h
    exact h.trans (weightedValue_le_lagrangian _ (hw.splitWeight hL))

/-- The two sides of the rainbow-cloning estimate. -/
theorem lagrangian_rainbowBlowup_bounds (P : Palette k V) (hL : 0 < L) :
    lagrangian P - (k.choose 2 : ℝ) / L ≤ lagrangian (P.rainbowBlowup L) ∧
      lagrangian (P.rainbowBlowup L) ≤ lagrangian P :=
  ⟨lagrangian_rainbowBlowup_ge P hL, lagrangian_rainbowBlowup_le P L⟩

end SingletonTransfer.Palette
