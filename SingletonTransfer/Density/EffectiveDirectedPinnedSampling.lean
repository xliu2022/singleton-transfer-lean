module

public import SingletonTransfer.Density.DirectedPinnedSample
public import SingletonTransfer.Density.RationalSamplingPrefix

/-! Uniform fixed-core guard sampling: the guard order precedes the ambient host and every core injection. -/

@[expose] public section

namespace SingletonTransfer.Palette

open SamplingProbability

universe u v
attribute [local instance] Classical.propDecidable

def pinnedPatternCountBound (K : Type u) [Fintype K] : ℕ :=
  3*(Fintype.card K+1)^2

theorem pinnedPatternCount_le (K : Type u) [Fintype K] :
    Fintype.card (Fin 3 × PinPattern K) ≤ pinnedPatternCountBound K := by
  have h : Fintype.card (PinPattern K) ≤ Fintype.card (Fin 2 → Option K) :=
    Fintype.card_le_of_injective (fun p : PinPattern K => p.val) Subtype.val_injective
  simpa only [pinnedPatternCountBound,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_option] using Nat.mul_le_mul_left 3 h

def pinnedDirectedGuardBound (K : Type u) [Fintype K] (a b : ℚ) : ℕ :=
  max 2 (SamplingBounds.prefixSampleBound 2 (pinnedPatternCountBound K) ((b-a)/2))

theorem pinnedDirectedGuardBound_ge_two (K : Type u) [Fintype K] (a b : ℚ) :
    2 ≤ pinnedDirectedGuardBound K a b := le_max_left _ _

theorem pinnedDirectedGuardBound_spec (K : Type u) [Fintype K]
    {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (m : ℕ) (hm : pinnedDirectedGuardBound K a b ≤ m) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (V : Type v) [Fintype V], N ≤ Fintype.card V → ∀ (P : Palette 3 V) (f : K ↪ V),
        P.HasMinCodegree ((b : ℝ)*Fintype.card V) →
        ∃ g : Fin m ↪ V, Disjoint (Set.range f) (Set.range g) ∧
          (P.clone (Sum.elim f g)).GuardCompletionAtLeast Sum.inr ((a : ℝ)*m) := by
  have haR : (0 : ℝ) ≤ a := Rat.cast_nonneg.mpr ha
  have habR : (a : ℝ) < b := Rat.cast_lt.mpr hab
  have hbR : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  let ε : ℝ := ((b : ℝ)-a)/2
  have hε : 0 < ε := div_pos (sub_pos.mpr habR) (by norm_num)
  have hε1 : ε ≤ 1 := by dsimp only [ε]; linarith only [haR,hbR]
  have haε : (a : ℝ)+ε ≤ 1 := by dsimp only [ε]; linarith only [habR,hbR]
  have heq : (a : ℝ)+2*ε = b := by dsimp only [ε]; ring
  have hεQ : (0 : ℚ) < (b-a)/2 := div_pos (sub_pos.mpr hab) (by norm_num)
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  obtain ⟨δ,hδ,N₀,hN₀⟩ := SamplingBounds.prefixSampleBound_spec
    2 (pinnedPatternCountBound K) 4 hεQ m ((le_max_right _ _).trans hm)
  have hcast : (((b-a)/2 : ℚ) : ℝ) = ε := by
    simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat,ε]
  rw [hcast] at hN₀
  obtain ⟨L,hL⟩ := exists_nat_gt ((Fintype.card K : ℝ)/ε)
  let N := max (Fintype.card K+N₀) (max 2 L)
  have hNpos : 0 < N := Nat.zero_lt_two.trans_le
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨N,hNpos,?_⟩
  intro V inst hV P f hP
  have hremaining : N₀ ≤ Fintype.card (Remaining f) := by
    rw [remaining_card]
    have h := (le_max_left (Fintype.card K+N₀) (max 2 L)).trans hV
    omega
  obtain ⟨hR,hsize,hbudget⟩ := hN₀ (Fintype.card (Remaining f)) hremaining
  let : Nonempty (Remaining f) := Fintype.card_pos_iff.mp hR
  have hcore : (Fintype.card K : ℝ) ≤ ε*Fintype.card V := by
    have hLV : L ≤ Fintype.card V :=
      ((le_max_right 2 L).trans (le_max_right (Fintype.card K+N₀) (max 2 L))).trans hV
    have h := (div_lt_iff₀ hε).mp (hL.trans_le (Nat.cast_le.mpr hLV))
    simpa only [mul_comm] using h.le
  have hsize' : 12/ε ≤ (m : ℝ) := by norm_num only [Nat.cast_ofNat] at hsize; exact hsize
  have hbudget' : (m : ℝ)^2/Fintype.card (Remaining f)+
      (Fintype.card (Fin 3 × PinPattern K) : ℝ)*(m : ℝ)^2*
        (4/Fintype.card (Remaining f)+Real.exp (-ε^2*(m : ℝ)/2)) < 1 := by
    apply lt_of_le_of_lt _ hbudget
    apply add_le_add le_rfl
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (pinnedPatternCount_le K)) (sq_nonneg _)
    · norm_num only [Nat.cast_ofNat]
      linarith only [hδ]
    · positivity
    · positivity
  obtain ⟨g,hg⟩ := exists_pinned_directed_sample P f m haR haε hε hε1 hm2 hsize'
    hcore hbudget' (by simpa only [heq] using hP)
  let g₀ : Fin m ↪ V := ⟨fun j => (g j).val,fun _ _ h => g.injective (Subtype.ext h)⟩
  refine ⟨g₀,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro v hvf hvg
    obtain ⟨k,hk⟩ := hvf
    obtain ⟨j,hj⟩ := hvg
    exact (g j).property ⟨k,hk.trans hj.symm⟩
  · exact hg

end SingletonTransfer.Palette
