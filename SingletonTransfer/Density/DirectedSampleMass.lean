module

public import SingletonTransfer.Density.DirectedSampling
public import SingletonTransfer.Density.SamplingPrefixMass

/-! A positive uniform mass of actual injective directed samples. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open TestSystem SamplingProbability

universe u
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] [Nonempty V]

theorem finiteProb_directed_sample_lower (P : Palette 3 V) (m : ℕ) {a ε : ℝ}
    (ha1 : a ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : 12/ε ≤ (m : ℝ)) (hP : P.HasMinCodegree (a*Fintype.card V)) :
    1-((m : ℝ)^2/Fintype.card V + 3*(m : ℝ)^2*
      (4/Fintype.card V+Real.exp (-ε^2*(m : ℝ)/2))) ≤
    finiteProb (fun f : Fin m → V => Function.Injective f ∧
      (sampledRainbow P f).HasMinCodegree ((a-ε)*m)) := by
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
  have h := finiteProb_injective_prefix_lower (δ := 4/Fintype.card V) P.completionPairSet
    (fun _ : Fin 3 => Function.Injective) m ha1 hε hε1 (by positivity) hm' hgood
    (fun s => by convert hbad s using 1; exact finiteProb_instances _ _ _ _ _)
  simp only [Fintype.card_fin,Nat.cast_ofNat] at h
  have hprefix : 1-((m : ℝ)^2/Fintype.card V + 3*(m : ℝ)^2*
      (4/Fintype.card V+Real.exp (-ε^2*(m : ℝ)/2))) ≤
      finiteProb (fun f : Fin m → V => Function.Injective f ∧
        ∀ s (e : Fin 2 ↪ Fin m), (a-ε)*m ≤ (outsideHits e f (P.completionPairSet s) : ℝ)) := by
    convert h using 1
    exact finiteProb_instances _ _ _ _ _
  apply hprefix.trans
  apply finiteProb_mono
  intro f hf
  refine ⟨hf.1,?_⟩
  intro s x hx
  have h := hf.2 s (⟨x ∘ finSuccAboveEquiv s,hx.comp (finSuccAboveEquiv s).injective⟩ :
    Fin 2 ↪ Fin m)
  exact h.trans (by exact_mod_cast outsideHits_le_sampled_completion P f s x hx)

end SingletonTransfer.Palette
