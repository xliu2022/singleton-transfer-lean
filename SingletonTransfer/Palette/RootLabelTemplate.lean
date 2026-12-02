module

public import SingletonTransfer.Palette.RootLabellingWeights
public import SingletonTransfer.Palette.CoordinateDegreeCloning
public import SingletonTransfer.Weighted.NormalizedRestriction
public import SingletonTransfer.Transforms.TernaryRepairConditions

/-!
# The literal completion of a root-labelled palette

The completion retains the actual data relation and fills every mixed
tuple whose root labels are distinct. Its fixed-coordinate probabilities
are the exact root and data mass expressions.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {q : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

def rootLabelTemplate (P : Palette 3 V) (ρ : V → Option (Fin q)) : Palette 3 V :=
  ((P.induce (rootDataColors ρ)).rootExtension q).clone (rootLabellingMap ρ)

theorem subset_rootLabelTemplate (P : Palette 3 V) (ρ : V → Option (Fin q))
    (hρ : NoRepeatedRootLabels P ρ) : P.tuples ⊆ (rootLabelTemplate P ρ).tuples := by
  intro t ht
  exact mem_clone.mpr ((rootLabellingHom P ρ hρ).map_tuple t ht)

theorem rootLabelTemplate_root_data_data (P : Palette 3 V) (ρ : V → Option (Fin q))
    (s : Fin 3) {x y z : V} {i : Fin q} (hx : ρ x = some i)
    (hy : ρ y = none) (hz : ρ z = none) :
    Fin.insertNth s x ![y, z] ∈ (rootLabelTemplate P ρ).tuples := by
  let Y : rootDataColors ρ := ⟨y, (mem_rootDataColors ρ y).mpr hy⟩
  let Z : rootDataColors ρ := ⟨z, (mem_rootDataColors ρ z).mpr hz⟩
  have hxmap := (rootLabellingMap_eq_inr_iff ρ x i).mpr hx
  have hpair : rootLabellingMap ρ ∘ ![y, z] = ![Sum.inl Y, Sum.inl Z] := by
    funext j
    fin_cases j
    · exact rootLabellingMap_data ρ Y
    · exact rootLabellingMap_data ρ Z
  apply mem_clone.mpr
  rw [comp_insertNth, hxmap, hpair]
  apply (mem_rootExtension_insertNth_root_iff (P.induce (rootDataColors ρ)) s i _).mpr
  simp [distinctRoots_pair_iff, Fin.forall_fin_two]

theorem rootLabelTemplate_root_root_data (P : Palette 3 V) (ρ : V → Option (Fin q))
    (s : Fin 3) {x y z : V} {i j : Fin q} (hij : i ≠ j)
    (hx : ρ x = some i) (hy : ρ y = some j) (hz : ρ z = none) :
    Fin.insertNth s x ![y, z] ∈ (rootLabelTemplate P ρ).tuples := by
  let Z : rootDataColors ρ := ⟨z, (mem_rootDataColors ρ z).mpr hz⟩
  have hxmap := (rootLabellingMap_eq_inr_iff ρ x i).mpr hx
  have hymap := (rootLabellingMap_eq_inr_iff ρ y j).mpr hy
  have hpair : rootLabellingMap ρ ∘ ![y, z] = ![Sum.inr j, Sum.inl Z] := by
    funext l
    fin_cases l
    · exact hymap
    · exact rootLabellingMap_data ρ Z
  apply mem_clone.mpr
  rw [comp_insertNth, hxmap, hpair]
  apply (mem_rootExtension_insertNth_root_iff (P.induce (rootDataColors ρ)) s i _).mpr
  simp [distinctRoots_pair_iff, Fin.forall_fin_two, Ne.symm hij]

theorem rootLabelTemplate_root_degree (P : Palette 3 V) (ρ : V → Option (Fin q))
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) (s : Fin 3) {x : V} {i : Fin q}
    (hx : ρ x = some i) :
    conditionalDegree (rootLabelTemplate P ρ) μ s x =
      rootLinkAvailable (rootBlockMass μ ρ) i := by
  rw [rootLabelTemplate, conditionalDegree_clone,
    (rootLabellingMap_eq_inr_iff ρ x i).mpr hx,
    conditionalDegree_rootExtension_root _ (hμ.pushWeight (rootLabellingMap ρ))]
  simp only [pushWeight_rootLabellingMap_root, rootLinkAvailable]

theorem rootLabelTemplate_data_degree (P : Palette 3 V) (ρ : V → Option (Fin q))
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (hD : 0 < mass μ (rootDataColors ρ)) (s : Fin 3) (x : rootDataColors ρ) :
    conditionalDegree (rootLabelTemplate P ρ) μ s x.val =
      dataLinkMixedAvailable (rootBlockMass μ ρ) +
        (1 - ∑ i, rootBlockMass μ ρ i) ^ 2 *
          conditionalDegree (P.induce (rootDataColors ρ))
            (normalizedRestriction μ (rootDataColors ρ)) s x := by
  let D := rootDataColors ρ
  have hdata : pushWeight (rootLabellingMap ρ) μ ∘ Sum.inl = fun y : D => μ y.val :=
    funext (pushWeight_rootLabellingMap_data ρ μ)
  have hsum : (∑ y : D, μ y.val) = mass μ D := Finset.sum_coe_sort D μ
  have hmass : mass μ D = 1 - ∑ i, rootBlockMass μ ρ i := by
    have h := rootDataMass_add_rootBlockMass hμ ρ
    change mass μ D + (∑ i, rootBlockMass μ ρ i) = 1 at h
    linarith only [h]
  have hscale : (fun y : D => μ y.val) =
      fun y => mass μ D * normalizedRestriction μ D y := by
    funext y
    exact (mul_div_cancel₀ _ hD.ne').symm
  rw [rootLabelTemplate, conditionalDegree_clone, rootLabellingMap_data,
    conditionalDegree_rootExtension_data _ (hμ.pushWeight (rootLabellingMap ρ)), hdata]
  simp only [pushWeight_rootLabellingMap_data, pushWeight_rootLabellingMap_root]
  rw [hsum, hscale, conditionalDegree_smul, hmass]
  unfold dataLinkMixedAvailable
  ring

end SingletonTransfer.Palette
