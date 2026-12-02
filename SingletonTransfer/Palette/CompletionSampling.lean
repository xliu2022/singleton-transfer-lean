module

public import SingletonTransfer.Palette.CompletionDegree
public import SingletonTransfer.Palette.RainbowDegreeSampling
public import SingletonTransfer.Density.SamplingPrefixExistence
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Concrete directed samples retain only distinct sample positions at every completion. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open TestSystem SamplingProbability Finset

universe u
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] {m : ℕ}

def completionPairSet (P : Palette 3 V) (f : Fin 3) (x : Fin 2 → V) : Finset V :=
  P.completionSet f (x ∘ (finSuccAboveEquiv f).symm)

theorem completeTuple_injective {W : Type*} (f : Fin 3)
    {x : OtherPositions f → W} (hx : Function.Injective x) {v : W}
    (hv : ∀ i, v ≠ x i) : Function.Injective (completeTuple f x v) := by
  intro i j hij
  by_cases hi : i = f
  · subst i
    by_cases hj : j = f
    · exact hj.symm
    · exact (hv ⟨j,hj⟩ (by simpa [completeTuple,hj] using hij)).elim
  · by_cases hj : j = f
    · subst j
      exact (hv ⟨i,hi⟩ (by simpa [completeTuple,hi] using hij.symm)).elim
    · exact congrArg Subtype.val (hx (by
        simpa [completeTuple,hi,hj] using hij : x ⟨i,hi⟩ = x ⟨j,hj⟩))

def sampledRainbowEmbedding (P : Palette 3 V) (g : Fin m ↪ V) :
    Embedding (sampledRainbow P g) P :=
  ⟨g,g.injective,(sampledRainbowHom P g).map_tuple⟩

theorem outsideHits_le_sampled_completion (P : Palette 3 V) (g : Fin m → V) (f : Fin 3)
    (x : OtherPositions f → Fin m) (hx : Function.Injective x) :
    outsideHits (⟨x ∘ finSuccAboveEquiv f,hx.comp (finSuccAboveEquiv f).injective⟩ :
      Fin 2 ↪ Fin m) g (P.completionPairSet f) ≤
        ((sampledRainbow P g).completionSet f x).card := by
  classical
  let e : Fin 2 ↪ Fin m := ⟨x ∘ finSuccAboveEquiv f,hx.comp (finSuccAboveEquiv f).injective⟩
  change outsideHits e g (P.completionPairSet f) ≤ _
  unfold outsideHits
  apply card_le_card_of_injOn Subtype.val
  · intro j hj
    apply (mem_completionSet _ _ _ _).mpr
    apply (mem_sampledRainbow P g _).mpr
    constructor
    · have hj' := (mem_filter.mp hj).2
      rw [completionPairSet,mem_completionSet] at hj'
      rw [completeTuple_comp]
      convert hj' using 1
      congr 1
      funext i
      simp only [Function.comp_def,e,Function.Embedding.coeFn_mk,Equiv.apply_symm_apply]
    · apply completeTuple_injective f hx
      intro i hi
      apply j.property
      exact ⟨(finSuccAboveEquiv f).symm i,by
        simpa only [e,Function.Embedding.coeFn_mk,Function.comp_def,Equiv.apply_symm_apply] using hi.symm⟩
  · intro j _ l _ h
    exact Subtype.ext h

end SingletonTransfer.Palette
