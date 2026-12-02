module

public import SingletonTransfer.Theorems.F32CodegreeDensity
public import SingletonTransfer.Theorems.Examples

/-! The manuscript's F₃,₂ examples, with their numerical seed now proved
inside the project rather than supplied as a premise. -/

@[expose] public section

namespace SingletonTransfer.Direct

theorem f32_density : CodegreeDensity.density f32 = (1/3:ℝ) := F32.f32_density

theorem f32_family_density_unconditional (q : ℕ) :
    CodegreeDensity.density (graph f32 q) = (2*(q:ℝ)+1)/(2*(q:ℝ)+3) :=
  f32_family_density f32_density q

theorem f32_first_unconditional :
    Fintype.card (Vertex (Fin 5) 1) = 135 ∧
    (graph f32 1).edges.card = 233 ∧
    CodegreeDensity.density (graph f32 1) = (3/5:ℝ) := f32_first f32_density

end SingletonTransfer.Direct
