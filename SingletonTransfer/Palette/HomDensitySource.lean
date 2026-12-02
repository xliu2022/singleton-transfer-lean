module

public import SingletonTransfer.Palette.HomDensityWeights
public import SingletonTransfer.Palette.BlowupHomDensity

/-! Source embeddings and arbitrary finite directed blowups in actual weighted homomorphism counts. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel

universe u v w
attribute [local instance] Classical.propDecidable
variable {k L : ℕ} {I : Type u} {J : Type v} {V : Type w}
  [Fintype I] [Fintype J] [Fintype V]

theorem homDensity_le_of_embedding {A : Palette k I} {B : Palette k J}
    (f : Embedding A B) (P : Palette k V) {μ : V → ℝ} (hμ : IsProbabilityWeight μ) :
    homDensity B P μ ≤ homDensity A P μ := by
  classical
  rw [homDensity_eq_mean,homDensity_eq_mean]
  have hpoint (g : J → V) : indicator (homFunctions B P) g ≤
      indicator (homFunctions A P) (g ∘ f) := by
    by_cases hg : g ∈ homFunctions B P
    · have hgf : g ∘ f ∈ homFunctions A P :=
        mem_homFunctions.mpr (fun t ht => mem_homFunctions.mp hg _ (f.map_tuple t ht))
      simp only [indicator,ite_eq_left hg,ite_eq_left hgf,le_refl]
    · simp only [indicator,ite_eq_right hg]
      split <;> norm_num
  calc
    _ ≤ mean (piWeight (fun _ : J => μ)) (fun g => indicator (homFunctions A P) (g ∘ f)) :=
      mean_mono (isProbabilityWeight_pi (fun _ => hμ)).1 hpoint
    _ = _ := mean_restrict_injective (fun _ : J => μ) (fun _ => hμ) f f.injective _

omit [Fintype V] in
def Embedding.blowup {A : Palette k I} {B : Palette k J} (f : Embedding A B) (L : ℕ) :
    Embedding (A.blowup L) (B.blowup L) where
  toFun x := (f x.1,x.2)
  injective := by
    intro x y h
    apply Prod.ext
    · exact f.injective (congrArg Prod.fst h)
    · exact congrArg (fun z : J × Fin L => z.2) h
  map_tuple := fun t ht => mem_blowup.mpr (f.map_tuple _ (mem_blowup.mp ht))

omit [Fintype J] in
theorem homDensity_blowup_lower_finite (A : Palette k I) (hA : A.Rainbow)
    (P : Palette k V) (hL : 0 < L) {μ : V → ℝ} (hμ : IsProbabilityWeight μ) :
    (homDensity A P μ)^(L^Fintype.card I) ≤ homDensity (A.blowup L) P μ := by
  classical
  let e := Fintype.equivFin I
  let B := A.image e
  have heq : homDensity B P μ = homDensity A P μ :=
    le_antisymm (homDensity_le_of_embedding (imageEquivEmbedding A e) P hμ)
      (homDensity_le_of_embedding (imageEquivInverseEmbedding A e) P hμ)
  have hbeq : homDensity (B.blowup L) P μ = homDensity (A.blowup L) P μ :=
    le_antisymm (homDensity_le_of_embedding ((imageEquivEmbedding A e).blowup L) P hμ)
      (homDensity_le_of_embedding ((imageEquivInverseEmbedding A e).blowup L) P hμ)
  have h := homDensity_blowup_lower B (hA.image e.injective) P hL hμ
  rwa [heq,hbeq] at h

end SingletonTransfer.Palette
