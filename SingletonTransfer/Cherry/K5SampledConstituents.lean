module

public import SingletonTransfer.Cherry.K5SimultaneousSample
public import SingletonTransfer.Reduced.InhabitedTransversals

/-! Sampled constituent palettes are literal inverse images of the
original relations. Their cardinal density equals the sampled block mean. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.K5Sampling

open WeightedKernel Reduced.Sampling K5Averaging
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v
variable {I : Type u} [LinearOrder I] {X : Type v}

def facePositions (e : Face 3 I) : Fin 3 ↪ Face 2 I :=
  ⟨KGraph.faceTuple e.val e.property,KGraph.faceTuple_injective e.val e.property⟩

def sampledPalette {ℓ : ℕ} (B : Face 3 I → (Fin 3 → X) → Prop)
    (ω : Face 2 I × Fin ℓ → X) (e : Face 3 I) : Palette 3 (Fin ℓ) where
  tuples := Finset.univ.filter (fun a => B e (fun i => ω (facePositions e i,a i)))

@[simp] theorem mem_sampledPalette {ℓ : ℕ} (B : Face 3 I → (Fin 3 → X) → Prop)
    (ω : Face 2 I × Fin ℓ → X) (e : Face 3 I) (a : Fin 3 → Fin ℓ) :
    a ∈ (sampledPalette B ω e).tuples ↔ B e (fun i => ω (facePositions e i,a i)) := by
  simp only [sampledPalette,Finset.mem_filter,Finset.mem_univ,true_and]

theorem sampledPalette_value {ℓ : ℕ} (B : Face 3 I → (Fin 3 → X) → Prop)
    (ω : Face 2 I × Fin ℓ → X) (e : Face 3 I) :
    ReducedConstituents.uniformValue (sampledPalette B ω e) =
      blockProductMean (facePositions e) (fun x => if B e x then (1 : ℝ) else 0) ω := by
  unfold ReducedConstituents.uniformValue blockProductMean mean piWeight uniformFinWeight
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_pow,one_pow,
    mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,sampledPalette,mul_one_div]

def sampledGraph {ℓ : ℕ} (hℓ : 0 < ℓ) (B : Face 3 I → (Fin 3 → X) → Prop)
    (ω : Face 2 I × Fin ℓ → X) : ReducedGraph 3 I :=
  ReducedGraph.ofConstituents (sampledPalette B ω) hℓ

theorem sampledGraph_uniformDense {ℓ : ℕ} (hℓ : 0 < ℓ)
    (B : Face 3 I → (Fin 3 → X) → Prop) (ω : Face 2 I × Fin ℓ → X)
    {d : ℝ} (h : ∀ e, d ≤ blockProductMean (facePositions e)
      (fun x => if B e x then (1 : ℝ) else 0) ω) :
    (sampledGraph hℓ B ω).UniformDense d := by
  apply (ReducedGraph.ofConstituents_uniformDense_iff _ hℓ d).mpr
  intro e
  have he := h e
  rw [← sampledPalette_value] at he
  exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hℓ) 3)).mp he

def Inhabited {t : ℕ} (B : Face 3 I → (Fin 3 → X) → Prop)
    (f : Fin t ↪o I) (σ : Fin 3 → Face 2 I → X) : Prop :=
  ∀ e : Face 3 (Fin t), B (Face.map f.toEmbedding e)
    (fun i => σ i (facePositions (Face.map f.toEmbedding e) i))

theorem inhabited_of_sample {ℓ t : ℕ} (hℓ : 0 < ℓ)
    (B : Face 3 I → (Fin 3 → X) → Prop) (ω : Face 2 I × Fin ℓ → X)
    (f : Fin t ↪o I) (σ : Fin 3 → (sampledGraph hℓ B ω).FaceSection)
    (hσ : (sampledGraph hℓ B ω).InhabitedTransversals f σ) :
    Inhabited B f (fun i p => ω (p,σ i p)) := by
  intro e
  exact (mem_sampledPalette B ω _ _).mp (hσ e)

end SingletonTransfer.Cherry.K5Sampling
