module

public import SingletonTransfer.Cherry.K5SampledConstituents

/-! The inhabited-transversal selection theorem with simultaneous
avoidance of arbitrary rare cherries. Parameters precede the alphabet. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.K5Sampling

open WeightedKernel Reduced.Sampling K5Averaging
attribute [local instance] Classical.propDecidable

universe v

abbrev DistinctSlots := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}

theorem exists_avoiding_inhabited (t : ℕ) (ht : 3 ≤ t) {d : ℝ} (hd : 0 < d) :
    ∃ m : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ (X : Type v) [Fintype X] (μ : X → ℝ), Palette.IsProbabilityWeight μ →
      ∀ (B : Face 3 (Fin m) → (Fin 3 → X) → Prop)
        (bad : Face 3 (Fin m) → Fin 3 → Fin 3 → X → X → Prop),
      (∀ e, d ≤ event (piWeight (fun _ : Fin 3 => μ)) (B e)) →
      (∀ e i j, i ≠ j → mean μ (fun x => event μ (bad e i j x)) ≤ τ) →
      ∃ f : Fin t ↪o Fin m, ∃ σ : Fin 3 → Face 2 (Fin m) → X,
        Inhabited B f σ ∧
        ∀ (e : Face 3 (Fin m)) (i j : Fin 3), i ≠ j → ∀ s s',
          ¬ bad e i j (σ s (facePositions e i)) (σ s' (facePositions e j)) := by
  obtain ⟨m,hm⟩ := ReducedGraph.exists_inhabited_transversals t ht (half_pos hd)
  obtain ⟨ℓ,hℓ,τ,hτ,hbudget⟩ := exists_sample_parameters
    (Fintype.card (Face 2 (Fin m))) (Fintype.card (Face 3 (Fin m)))
    (Fintype.card (Face 3 (Fin m) × DistinctSlots)) hd
  refine ⟨m,τ,hτ,?_⟩
  intro X _ μ hμ B bad hden hbad
  let p (z : Face 3 (Fin m) × DistinctSlots) := facePositions z.1 z.2.val.1
  let q (z : Face 3 (Fin m) × DistinctSlots) := facePositions z.1 z.2.val.2
  have hpq (z : Face 3 (Fin m) × DistinctSlots) : p z ≠ q z :=
    fun h => z.2.property ((facePositions z.1).injective h)
  obtain ⟨ω,hω,havoid⟩ := exists_good_block_sample hℓ hd hμ facePositions
    (fun e x => if B e x then (1 : ℝ) else 0)
    (fun e x => by split_ifs <;> constructor <;> norm_num)
    hden p q hpq (fun z => bad z.1 z.2.val.1 z.2.val.2)
    (fun z => hbad z.1 z.2.val.1 z.2.val.2 z.2.property) hbudget
  have hR := sampledGraph_uniformDense hℓ B ω (fun e => (hω e).le)
  obtain ⟨f,σ,hσ⟩ := hm m le_rfl (sampledGraph hℓ B ω) hR
  refine ⟨f,fun s p => ω (p,σ s p),inhabited_of_sample hℓ B ω f σ hσ,?_⟩
  intro e i j hij s s'
  exact havoid (e,⟨(i,j),hij⟩) (σ s (facePositions e i)) (σ s' (facePositions e j))

end SingletonTransfer.Cherry.K5Sampling
