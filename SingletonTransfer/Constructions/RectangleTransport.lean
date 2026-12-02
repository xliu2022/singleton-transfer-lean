module

public import SingletonTransfer.Constructions.RectangleReindex

/-! # Rectangle counts under an arbitrary equivalence of coordinate positions -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FiniteConstraints

universe u v w

variable {K : Type u} {T : Type v} {V : Type w}
  [Fintype K] [DecidableEq K] [Fintype T] [DecidableEq T]
  [Fintype V] [DecidableEq V]

def coordinatePull (e : K ≃ T) (R : Finset (K → V)) : Finset (T → V) :=
  Finset.univ.filter fun x => (x ∘ e) ∈ R

omit [DecidableEq K] in
@[simp] theorem mem_coordinatePull (e : K ≃ T) (R : Finset (K → V)) (x : T → V) :
    x ∈ coordinatePull e R ↔ (x ∘ e) ∈ R := by
  simp [coordinatePull]

theorem card_coordinatePull_inter_pi (e : K ≃ T) (R : Finset (K → V))
    (Z : T → Finset V) :
    (coordinatePull e R ∩ Fintype.piFinset Z).card =
      (R ∩ Fintype.piFinset fun i => Z (e i)).card := by
  apply Finset.card_bij (fun x _ => x ∘ e)
  · intro x hx
    obtain ⟨hx, hZ⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨(mem_coordinatePull e R x).mp hx,
      Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hZ (e i))⟩
  · intro x _ y _ h
    funext j
    have hj := congrFun h (e.symm j)
    simpa using hj
  · intro y hy
    obtain ⟨hy, hZ⟩ := Finset.mem_inter.mp hy
    refine ⟨y ∘ e.symm, Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
    · apply (mem_coordinatePull e R _).mpr
      simpa only [Function.comp_def, Equiv.symm_apply_apply] using hy
    · apply Fintype.mem_piFinset.mpr
      intro j
      simpa using Fintype.mem_piFinset.mp hZ (e.symm j)
    · funext i
      simp

theorem card_pi_equiv (e : K ≃ T) (Z : T → Finset V) :
    (Fintype.piFinset Z).card = (Fintype.piFinset fun i => Z (e i)).card := by
  have hfull : coordinatePull e (Finset.univ : Finset (K → V)) = Finset.univ := by
    ext x
    simp
  simpa only [hfull, Finset.univ_inter] using
    card_coordinatePull_inter_pi e Finset.univ Z

theorem rectangleLower_coordinatePull (e : K ≃ T) (R : Finset (K → V))
    {p ζ : ℝ} (hR : ∀ Z : K → Finset V,
      p * (Fintype.piFinset Z).card - ζ * (Fintype.card V : ℝ) ^ Fintype.card K ≤
        (R ∩ Fintype.piFinset Z).card) :
    ∀ Z : T → Finset V,
      p * (Fintype.piFinset Z).card - ζ * (Fintype.card V : ℝ) ^ Fintype.card T ≤
        (coordinatePull e R ∩ Fintype.piFinset Z).card := by
  intro Z
  rw [card_coordinatePull_inter_pi, card_pi_equiv e Z, ← Fintype.card_congr e]
  exact hR _

end SingletonTransfer.FiniteConstraints
