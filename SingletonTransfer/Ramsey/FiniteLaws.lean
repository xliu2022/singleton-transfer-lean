module

public import SingletonTransfer.Ramsey.FiniteFamily
public import SingletonTransfer.Weighted.LawGrid

/-!
# Simultaneous ordered homogenization of finite probability observations

Quantizing each actual finite law gives a finite colour record. Ordinary
finite face Ramsey theory therefore supplies one increasing index set on
which all discrete records agree and every law of the same ordered shape
is close in the full finite law distance.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Ramsey

open WeightedKernel

universe u v w
attribute [local instance] Classical.propDecidable

variable {ι : Type u} [Fintype ι] (d : ι → ℕ)
  (C : ι → Type v) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
  (A : ι → Type w) [∀ i, Fintype (A i)]

/-- The index bound precedes every actual host, all finite observation
laws, and all discrete constituent records. -/
theorem exists_homogeneous_finite_laws (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ,
      ∀ χ : ∀ i, Face (d i) (Fin n) → C i,
      ∀ μ : ∀ i, Face (d i) (Fin n) → A i → ℝ,
      (∀ i e, Palette.IsProbabilityWeight (μ i e)) →
        ∃ f : Fin m ↪o Fin n,
          ∀ i (e e' : Face (d i) (Fin m)),
            χ i (Face.map f.toEmbedding e) = χ i (Face.map f.toEmbedding e') ∧
              lawDistance (μ i (Face.map f.toEmbedding e))
                (μ i (Face.map f.toEmbedding e')) < η := by
  choose K _hK hgrid using fun i => exists_law_grid (A := A i) hη
  let B (i : ι) := C i × (A i → Fin (K i+1))
  let : ∀ i, Nonempty (B i) := fun i => ⟨Classical.choice inferInstance, fun _ => 0⟩
  obtain ⟨n, hn⟩ := exists_mono_face_family (C := B) d m
  refine ⟨n, ?_⟩
  intro χ μ hμ
  obtain ⟨f, c, hc⟩ := hn (fun i e => (χ i e, lawGrid (K i) (μ i e)))
  refine ⟨f, ?_⟩
  intro i e e'
  have heq := (hc i e).trans (hc i e').symm
  exact ⟨congrArg Prod.fst heq, hgrid i _ _ (hμ i _) (hμ i _)
    (congrArg Prod.snd heq)⟩

end SingletonTransfer.Ramsey
