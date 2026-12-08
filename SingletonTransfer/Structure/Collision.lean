module

public import SingletonTransfer.Structure.CollisionRoot
public import SingletonTransfer.Structure.CollisionData
public import SingletonTransfer.Structure.StrongConcavity
public import SingletonTransfer.Constructions.RootClassRepresentation
public import SingletonTransfer.Density.OrdinaryUpper

/-!
# Joint root and data collision deficit

Both loss terms are proved from the actual tuple polynomial.  The final
representation theorem applies to every admissible choice of roots in a
finite hypergraph.  Missing root labels have weight zero, while data weights
are unchanged by the representation.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

variable {n k q : ℕ} {V : Type*}

def selectedRootMass [Fintype V] (w : V ⊕ Fin q → ℝ) : ℝ := ∑ r, w (Sum.inr r)

def selectedRootVariance [Fintype V] (w : V ⊕ Fin q → ℝ) : ℝ :=
  ∑ r, (w (Sum.inr r) - selectedRootMass w / (q : ℝ))^2

/-- Lemma 2.4's two losses, retained simultaneously for the ordinary extension. -/
theorem simpleRootExtension_joint_collision_deficit [Fintype V]
    (P : Palette (n + 3) V) (q : ℕ) (hq : 0 < q)
    {w : V ⊕ Fin q → ℝ} (hw : IsProbabilityWeight w) {a : ℝ}
    (hdata : lagrangian P ≤ a) :
    phi q (n + 3) a - weightedValue (P.simpleRootExtension q) w ≥
      phi q (n + 3) a - phiObjective q (n + 3) a (selectedRootMass w) +
      ((n + 3).choose 2 : ℝ) * (1 - selectedRootMass w)^(n + 1) *
        selectedRootVariance w +
      ((n + 3 : ℕ) : ℝ) * selectedRootMass w * (1 - selectedRootMass w)^n *
        ∑ v, w (Sum.inl v)^2 := by
  have hr := weightedValue_rootExtension_add_variance_le_objective P q hq (by omega) hw hdata
  have hd := weightedValue_simpleRootExtension_add_dataCollision_le P q hw.1
  have ht : (∑ v : V, w (Sum.inl v)) = 1 - selectedRootMass w := by
    have ht := hw.2
    rw [Fintype.sum_sum_type] at ht
    dsimp [selectedRootMass]
    linarith
  rw [ht] at hd
  simp only [selectedRootMass, selectedRootVariance, show n + 3 - 2 = n + 1 by omega] at *
  linarith only [hr, hd]

section Representation

variable [Fintype V] [DecidableEq V]

/-- The actual injective root partition also maps into the ordinary extension. -/
def rootPartitionSimpleHom (P : Palette k V) (hP : P.Rainbow)
    (R : Finset V) (hR : R.card ≤ q) : Hom P ((P.induce Rᶜ).simpleRootExtension q) where
  toFun := rootPartitionMap R (rootLabel R hR)
  map_tuple := fun t ht => mem_simpleRootExtension.mpr
    ⟨(rootPartitionHom P R hR (hP.noRepeatedRoots R)).map_tuple t ht,
      (rootPartitionMap_injective R (rootLabel R hR)).comp (hP t ht)⟩

theorem pushWeight_rootPartitionMap_data (R : Finset V) (e : R ↪ Fin q)
    (w : V → ℝ) (v : (Rᶜ : Finset V)) :
    pushWeight (rootPartitionMap R e) w (Sum.inl v) = w v := by
  classical
  have hv : v.val ∉ R := Finset.mem_compl.mp v.property
  have he (x : V) : rootPartitionMap R e x = Sum.inl v ↔ x = v.val := by
    by_cases hx : x ∈ R
    · have hne : x ≠ v.val := fun h => hv (h ▸ hx)
      simp [rootPartitionMap, hx, hne]
    · simp [rootPartitionMap, hx, Subtype.ext_iff]
  simp only [pushWeight, Finset.sum_filter, he]
  simp

/-- Unused distinguished labels are genuinely padded by zero. -/
theorem pushWeight_rootPartitionMap_unused_root (R : Finset V) (e : R ↪ Fin q)
    (w : V → ℝ) (r : Fin q) (hr : r ∉ Set.range e) :
    pushWeight (rootPartitionMap R e) w (Sum.inr r) = 0 := by
  classical
  have he (x : V) : rootPartitionMap R e x ≠ Sum.inr r := by
    intro hx
    obtain ⟨hmem, hlabel⟩ := (rootPartitionMap_eq_inr_iff R e x r).mp hx
    exact hr ⟨⟨x, hmem⟩, hlabel⟩
  simp [pushWeight, he]

/-- The exact joint deficit for any selected roots in an actual rainbow palette. -/
theorem rootPartition_joint_collision_deficit
    (P : Palette (n + 3) V) (hP : P.Rainbow) (R : Finset V) (hR : R.card ≤ q)
    (hq : 0 < q) {w : V → ℝ} (hw : IsProbabilityWeight w) {a : ℝ}
    (hdata : lagrangian (P.induce Rᶜ) ≤ a) :
    let z := pushWeight (rootPartitionMap R (rootLabel R hR)) w
    phi q (n + 3) a - weightedValue P w ≥
      phi q (n + 3) a - phiObjective q (n + 3) a (selectedRootMass z) +
      ((n + 3).choose 2 : ℝ) * (1 - selectedRootMass z)^(n + 1) *
        selectedRootVariance z +
      ((n + 3 : ℕ) : ℝ) * selectedRootMass z * (1 - selectedRootMass z)^n *
        ∑ v : (Rᶜ : Finset V), w v^2 := by
  let f := rootPartitionSimpleHom P hP R hR
  have hv := f.weightedValue_le hw.1
  have hj := simpleRootExtension_joint_collision_deficit (P.induce Rᶜ) q hq
    (hw.pushWeight f) hdata
  change weightedValue P w ≤ weightedValue ((P.induce Rᶜ).simpleRootExtension q)
    (pushWeight (rootPartitionMap R (rootLabel R hR)) w) at hv
  change phi q (n + 3) a - weightedValue ((P.induce Rᶜ).simpleRootExtension q)
    (pushWeight (rootPartitionMap R (rootLabel R hR)) w) ≥ _ at hj
  dsimp only at ⊢
  have hd (v : (Rᶜ : Finset V)) : pushWeight f w (Sum.inl v) = w v :=
    pushWeight_rootPartitionMap_data R (rootLabel R hR) w v
  simp only [hd] at hj
  change phi q (n + 3) a - weightedValue P w ≥ _
  exact le_trans hj (sub_le_sub_left hv _)

/-- The data capacity premise follows from the literal hom-free root class. -/
theorem rootPartition_joint_collision_deficit_of_deficient
    {ι : Type*} {W : ι → Type*} (A : ∀ i, Palette (n + 3) (W i))
    (P : Palette (n + 3) V) (hP : P.Rainbow) (hPsym : P.Symmetric)
    (R : Finset V) (hR : R.card ≤ q) (hq : 0 < q)
    (hD : Deficient A (P.induce Rᶜ)) {w : V → ℝ} (hw : IsProbabilityWeight w) :
    let a := ordinaryDeficientCapacity A
    let z := pushWeight (rootPartitionMap R (rootLabel R hR)) w
    phi q (n + 3) a - weightedValue P w ≥
      phi q (n + 3) a - phiObjective q (n + 3) a (selectedRootMass z) +
      ((n + 3).choose 2 : ℝ) * (1 - selectedRootMass z)^(n + 1) *
        selectedRootVariance z +
      ((n + 3 : ℕ) : ℝ) * selectedRootMass z * (1 - selectedRootMass z)^n *
        ∑ v : (Rᶜ : Finset V), w v^2 :=
  rootPartition_joint_collision_deficit P hP R hR hq hw
    (lagrangian_le_ordinaryDeficientCapacity hD (hP.induce _) (hPsym.induce _))

end Representation

end SingletonTransfer.Palette
