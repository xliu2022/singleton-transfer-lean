module

public import SingletonTransfer.Regularity.HierarchyFaceEncodingExact
public import SingletonTransfer.Regularity.RankTwoBoundaryVolumes

/-!
# Actual volumes of exact pair-profile encodings

The encoded face partition has exactly the original pair-profile fibres.
Its coarse-volume floor therefore follows from actual global balance.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.ComplexPartition
open PartiteComplex FacePartition
universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {a : ℕ → ℕ} {σ : ℝ} {n : ℕ}

/-- Every nonempty encoded triple cell has the sharp actual floor. -/
theorem BalancedProfiles.rankThree_encoded_cell_volume
    {P : Labeling V 2 a} (hbalance : BalancedProfiles P σ)
    (ha1 : a 1 = 1) (ha2 : 0 < a 2) (hσ : σ < 1)
    (hsize : ∀ i, Fintype.card (V i) = n)
    (e : Face 3 I) (p : (P.asFacePartition (k := 3)).Profile e)
    (hp : ((P.asFacePartition (k := 3)).cell e p).Nonempty) :
    rankTwoTripleDensityFloor (a 2) σ * (n : ℝ) ^ 3 ≤
      ((P.asFacePartition (k := 3)).cell e p).card := by
  obtain ⟨x, hx⟩ := hp
  have hx' := ((P.asFacePartition (k := 3)).mem_cell e p x).mp hx
  rw [← hx', asFacePartition_cell_eq_fiber (k := 3) P (by decide) e x]
  have hv := (hbalance.rankTwo_triple_labelCell_volume ha1 ha2 hσ hsize e
    (ofAssignment (P.restrict e.val) x)).1
  simpa only [local_labelCell_eq_fiber] using hv

end SingletonTransfer.Regularity.ComplexPartition
