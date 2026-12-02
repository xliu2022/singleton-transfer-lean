module

public import SingletonTransfer.Palette.CoreAxisColouredComputation
public import SingletonTransfer.Palette.SingleCoreAxisCompiler
public import SingletonTransfer.Palette.EffectiveCoreAxisRealizations
public import SingletonTransfer.Palette.VariableFaceCatalogueFamily
public import SingletonTransfer.Palette.VariableFaceCatalogueRepresentation
public import SingletonTransfer.Regularity.VariablePinnedPositiveRealization
public import SingletonTransfer.Cherry.ManuscriptObservation
public import SingletonTransfer.Density.CherryCountingCriterion
public import SingletonTransfer.Palette.DirectedCliqueMarginalsSmallOrders
public meta import SingletonTransfer.Palette.CoreAxisColouredComputation
public meta import SingletonTransfer.Palette.SingleCoreAxisCompiler
public meta import SingletonTransfer.Palette.EffectiveCoreAxisRealizations
public meta import SingletonTransfer.Palette.VariableFaceCatalogueFamily
public meta import SingletonTransfer.Palette.VariableFaceCatalogueRepresentation
public meta import SingletonTransfer.Regularity.VariablePinnedPositiveRealization
public meta import SingletonTransfer.Cherry.ManuscriptObservation
public meta import SingletonTransfer.Density.CherryCountingCriterion
public meta import SingletonTransfer.Palette.DirectedCliqueMarginalsSmallOrders

@[expose] public section

open SingletonTransfer

#print axioms CoreAxis.exists_coloured_universal_product_compiler
#print axioms CoreAxis.colouredUniversalOrder_spec
#print axioms SingleCoreAxis.universalOrder_spec
#print axioms SingleCoreAxis.computedRealizationProduct_spec
#print axioms VariableFaceCatalogue.exists_exact_representation
#print axioms VariableFaceCatalogue.exists_bounded_catalogue_representation
#print axioms VariableFaceCatalogue.exists_rational_threshold_equivalent
#print axioms VariableFaceCatalogue.repeatedMember_has_two
#print axioms Regularity.RankHostGeometry.exists_pinned_counting_sample_at_manuscript_order
#print axioms Regularity.exists_variable_pinned_face_catalogue_extraction
#print axioms Regularity.exists_variable_positive_realization
#print axioms KGraph.exists_positive_dependent_realization
#print axioms Palette.homDensity_finiteSupport
#print axioms Palette.support_mass_pow_mul_homDensity_induce_le
#print axioms Cherry.exists_evaluation_count_at_manuscript_constants_order
#print axioms CherryDensity.density_le_of_ordered_palette_count_seeds
#print axioms CherryDensity.exists_weighted_face_sum
#print axioms Palette.exists_directed_complete_marginals_bounded_order
#print axioms Palette.uniform_complete_marginals_missing_order_counterexample

-- The concrete universal assignment has one vertex when its pattern
-- budget is one and there is exactly one type and one label per face.
#eval FacePalette.effectiveUniversalOrder (k := 2) (A := Fin 1) (C := fun _ => Fin 1) 1

-- Exact variable-size enumeration: one auxiliary type, no core vertices,
-- and the only possible nonempty proper-face alphabets and relations.
#eval (VariableFaceCatalogue.candidates (s := 1) (n := 1) (T := 1)
  (KGraph.empty 2 (Fin 0)) ∅ (0 : ℚ)).card

#eval (VariableFaceCatalogue.familyCandidates (s := 1) (n := 1) (T := 1)
  (ι := Fin 1) (B := fun _ => Fin 0)
  (fun _ => KGraph.empty 2 (Fin 0)) (fun _ => ∅) (0 : ℚ)).card

def emptyCompilerFactor : CoreFacePalette 1 (Fin 0) (Fin 0) (fun _ => Fin 1) where
  aux := ⟨fun _ => ∅⟩
  core := KGraph.empty 2 (Fin 0)
  links := fun _ => ∅

#eval SingleCoreAxis.universalOrder (I := Unit) (fun _ => emptyCompilerFactor)
  (κ := Fin 0) (n := fun _ => 0) (fun a => Fin.elim0 a) (Fin 0) 2
