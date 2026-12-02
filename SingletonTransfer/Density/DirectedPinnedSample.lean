module

public import SingletonTransfer.Density.PinnedNeighbors

/-! One actual sample outside a fixed core preserves every completion pair in the full sampled relation. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open TestSystem SamplingProbability

universe u v
attribute [local instance] Classical.propDecidable
variable {K : Type u} {V : Type v} [Fintype K] [Fintype V]

theorem exists_pinned_directed_sample (P : Palette 3 V) (f : K ↪ V)
    [Nonempty (Remaining f)] (m : ℕ) {a ε : ℝ}
    (ha : 0 ≤ a) (haε : a+ε ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm2 : 2 ≤ m) (hm : 12/ε ≤ (m : ℝ))
    (hcore : (Fintype.card K : ℝ) ≤ ε*Fintype.card V)
    (hbudget : (m : ℝ)^2/Fintype.card (Remaining f)+
      (Fintype.card (Fin 3 × PinPattern K) : ℝ)*(m : ℝ)^2*
        (4/Fintype.card (Remaining f)+Real.exp (-ε^2*(m : ℝ)/2)) < 1)
    (hP : P.HasMinCodegree ((a+2*ε)*Fintype.card V)) :
    ∃ g : Fin m ↪ Remaining f,
      (P.clone (joinedCoreEmbedding f g)).GuardCompletionAtLeast Sum.inr (a*m) := by
  have hm' : 4*((Fintype.card (Fin 2) : ℝ)+1)/ε ≤ m := by
    norm_num only [Fintype.card_fin,Nat.cast_ofNat] at ⊢
    exact hm
  have hbad (t : Fin 3 × PinPattern K) :
      finiteProb (fun x : Fin 2 → Remaining f => ¬ Function.Injective x) ≤
        4/(Fintype.card (Remaining f) : ℝ) := by
    have h := finiteProb_noninjective_le (J := Fin 2) (V := Remaining f)
    norm_num only [Fintype.card_fin,Nat.cast_ofNat,OfNat.ofNat] at h
    exact h
  have hb' : (m : ℝ)^2/Fintype.card (Remaining f)+
      (Fintype.card (Fin 3 × PinPattern K) : ℝ)*(m : ℝ)^Fintype.card (Fin 2)*
        (4/Fintype.card (Remaining f)+Real.exp (-ε^2*(m : ℝ)/2)) < 1 := by
    simpa only [Fintype.card_fin] using hbudget
  obtain ⟨g,hg⟩ := exists_injective_prefix_sample (pinnedNeighbors P f)
    (fun _ : Fin 3 × PinPattern K => Function.Injective) m haε hε hε1 (by positivity) hm'
    (pinnedNeighbors_lower P f ha hε.le hP hcore)
    (fun t => by convert hbad t using 1; exact finiteProb_instances _ _ _ _ _) hb'
  refine ⟨g,?_⟩
  intro s x hx
  let y := x ∘ finSuccAboveEquiv s
  obtain ⟨p,e,hrep⟩ := exists_pair_pin_pattern hm2 y (hx.comp (finSuccAboveEquiv s).injective)
  have h := hg (s,p) e
  rw [add_sub_cancel_right] at h
  apply h.trans
  have hh := Nat.cast_le (α := ℝ).mpr (outsideHits_le_joined_guard P f g s x p e hrep)
  convert hh using 1
  congr 2
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

end SingletonTransfer.Palette
