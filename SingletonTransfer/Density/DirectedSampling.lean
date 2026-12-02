module

public import SingletonTransfer.Palette.CompletionSampling
public import SingletonTransfer.Density.SamplingPrefixParameters

/-! All three directed codegrees survive one actual injective sample. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open TestSystem SamplingProbability

universe u
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] [Nonempty V]

theorem exists_directed_sample (P : Palette 3 V) (m : ℕ) {a ε : ℝ}
    (ha1 : a ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : 12/ε ≤ (m : ℝ))
    (hbudget : (m : ℝ)^2/Fintype.card V + 3*(m : ℝ)^2*
      (4/Fintype.card V+Real.exp (-ε^2*(m : ℝ)/2)) < 1)
    (hP : P.HasMinCodegree (a*Fintype.card V)) :
    ∃ g : Fin m ↪ V, (sampledRainbow P g).HasMinCodegree ((a-ε)*m) := by
  have hm' : 4*((Fintype.card (Fin 2) : ℝ)+1)/ε ≤ m := by
    norm_num only [Fintype.card_fin,Nat.cast_ofNat] at ⊢
    exact hm
  have hbad (s : Fin 3) : finiteProb (fun x : Fin 2 → V => ¬ Function.Injective x) ≤
      4/(Fintype.card V : ℝ) := by
    have h := finiteProb_noninjective_le (J := Fin 2) (V := V)
    norm_num only [Fintype.card_fin,Nat.cast_ofNat,OfNat.ofNat] at h
    exact h
  have hgood (s : Fin 3) (x : Fin 2 → V) (hx : Function.Injective x) :
      a*Fintype.card V ≤ (P.completionPairSet s x).card :=
    hP s (x ∘ (finSuccAboveEquiv s).symm) (hx.comp (finSuccAboveEquiv s).symm.injective)
  have hb' : (m : ℝ)^2/Fintype.card V +
      (Fintype.card (Fin 3) : ℝ)*(m : ℝ)^Fintype.card (Fin 2)*
        (4/Fintype.card V+Real.exp (-ε^2*(m : ℝ)/2)) < 1 := by
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using hbudget
  obtain ⟨g,hg⟩ := exists_injective_prefix_sample P.completionPairSet
    (fun _ : Fin 3 => Function.Injective) m ha1 hε hε1 (by positivity) hm' hgood
    (fun s => by convert hbad s using 1; exact finiteProb_instances _ _ _ _ _) hb'
  refine ⟨g,?_⟩
  intro s x hx
  have h := hg s (⟨x ∘ finSuccAboveEquiv s,hx.comp (finSuccAboveEquiv s).injective⟩ : Fin 2 ↪ Fin m)
  exact h.trans (by exact_mod_cast outsideHits_le_sampled_completion P g s x hx)

end SingletonTransfer.Palette
