# 原稿 67 条编号结论的形式化对应

当前权威索引。66 条按原陈述完成；第 6.11 条的原文缺少阶数条件，另有形式化反例与完整修正版。原稿未修改。机器可读记录见 `theorem-map.json` 和 `verification/phase46-manuscript-coverage.json`。

| 编号 | 原稿标题 | 状态 | 公开入口 |
|---|---|---|---|
| 1.1 | The polynomial transformation | 已证并通过内核重放 | `OrdinaryTransfer.effective_ordinary_transfer`<br>`UniformPaletteTransfer.effective_uniform_transfer`<br>`VertexPairPaletteTransfer.computedGraph_spec` |
| 1.2 | The rational transformation | 已证并通过内核重放 | `rationalSingletonAlgorithm_spec`<br>`ShadowCherryTransfer.computedGraph_spec` |
| 1.3 | corollary | 已证并通过内核重放 | `ThreeTestTransfer.algorithm_spec` |
| 2.1 | Reduction to maximal tests | 已证并通过内核重放 | `TestDensity.density_eq_maximal`<br>`TestDensity.density_eq_erase_nonmaximal`<br>`TestDensity.density_eq_erase_empty`<br>`TestDensity.density_eq_permute` |
| 2.2 | Ordinary density | 已证并通过内核重放 | `TestDensity.density_empty_eq_ordinary`<br>`TestDensity.density_singleton_eq_ordinary` |
| 2.3 | The zero-density cases | 已证并通过内核重放 | `TestDensity.density_fullFace_eq_zero`<br>`TestDensity.density_eq_zero_of_full_mem` |
| 3.1 | lemma | 已证并通过内核重放 | `Palette.rootClassCapacity_eq_phi`<br>`Palette.ordinaryRootClassCapacity_eq_phi`<br>`Palette.rootClassCapacity_lt_one`<br>`Palette.ordinaryRootClassCapacity_lt_one` |
| 3.2 | A mixing kernel on a dense relation | 已证并通过内核重放 | `WeightedKernel.exists_mixingKernel`<br>`WeightedKernel.exists_selfAdjoint_mixingKernel` |
| 3.3 | Independent and cross-independent sets | 已证并通过内核重放 | `WeightedKernel.cross_mass_le_pi`<br>`WeightedKernel.independent_mass_le_pi` |
| 3.4 | A heavy coordinate section | 已证并通过内核重放 | `WeightedKernel.exists_heavy_coordinate_section` |
| 3.5 | Exact clique marginals | 已证并通过内核重放 | `Palette.exists_exact_clique_marginals`<br>`Palette.exists_exact_clique_marginals_of_optimal` |
| 3.6 | Moment bounds | 已证并通过内核重放 | `Palette.optimal_weight_moment_bounds_nat` |
| 3.7 | Concentration on one coordinate | 已证并通过内核重放 | `CoordinateBudget.exists_heavy_coordinate_of_min` |
| 3.8 | Product lemma | 已证并通过内核重放 | `Palette.exists_rootClass_factor_of_product_hom` |
| 3.9 | Face-colouring realization | 已证并通过内核重放 | `FinitePalette.faceCompiler`<br>`FinitePalette.faceCompiler_properties` |
| 4.1 | Simultaneous density transformation | 已证并通过内核重放 | `rationalSingletonAlgorithm`<br>`rationalSingletonAlgorithm_spec`<br>`manuscriptRationalSingletonBound` |
| 4.2 | Restriction and supersaturation | 已证并通过内核重放 | `KGraph.TestDense.induce_of_card_test_union`<br>`TestDensity.exists_supersaturation_above_density` |
| 4.3 | Codegree and the full-block test | 已证并通过内核重放 | `GeneralCodegreeDensity.density_eq_fullBlock`<br>`GeneralCodegreeDensity.tendsto_finiteDensity` |
| 4.4 | Complete-grid supersaturation | 已证并通过内核重放 | `WeightedKernel.exists_dense_grid_count`<br>`KGraph.exists_blowup_copy_density` |
| 4.5 | Density of the join construction | 已证并通过内核重放 | `JoinDensity.capacity_eq_psi`<br>`JoinDensity.psi_le_density_of_outside` |
| 4.6 | A linear multipartite relation meeting large boxes | 已证并通过内核重放 | `LinearBoxHitter.effectiveHitter`<br>`LinearBoxHitter.effectiveHitter_spec`<br>`LinearBoxHitter.hitterOrder_pos`<br>`LinearBoxHitter.dvd_hitterOrder` |
| 4.7 | Linear constraints preserve positive copy density | 已证并通过内核重放 | `FiniteConstraints.count_linear_constraints_lower`<br>`FiniteConstraints.count_injective_linear_constraints_lower` |
| 4.8 | One-step transformation | 已证并通过内核重放 | `MixedTree.density_graphFamily_eq_psi_one`<br>`MixedTree.no_joinPartition_one`<br>`MixedTree.step` |
| 4.9 | Iteration | 已证并通过内核重放 | `MixedTree.iterate_properties`<br>`MixedTree.packed_iterate_properties`<br>`MixedTree.iterate` |
| 4.10 | Averaging outside a random injection | 已证并通过内核重放 | `InjectionChannel.normSq_outsideMean_eq`<br>`InjectionChannel.exact_meanZeroBound_pi`<br>`InjectionChannel.jointMean_common_order_abs_le`<br>`InjectionChannel.exactError` |
| 4.11 | Completing two sections to an edge | 已证并通过内核重放 | `KGraph.exists_anchored_cross_edge_manuscript` |
| 4.12 | Independent-set measure | 已证并通过内核重放 | `KGraph.Independent.product_mass_le_manuscript`<br>`KGraph.exists_product_independent_order` |
| 4.13 | A large coordinate section | 已证并通过内核重放 | `KGraph.Independent.exists_product_heavy_section_manuscript` |
| 4.14 | Concentration of heavy sections | 已证并通过内核重放 | `KGraph.exists_heavy_pin_concentration_order`<br>`KGraph.heavyPinRadius` |
| 4.15 | Concentration on one coordinate | 已证并通过内核重放 | `KGraph.exists_product_closure_order`<br>`KGraph.productClosureThreshold`<br>`KGraph.productClosureRadius` |
| 4.16 | Concentration of the independent parts | 已证并通过内核重放 | `KGraph.manuscript_root_concentration_finite`<br>`KGraph.ManuscriptRootOrderConditions` |
| 4.17 | Uniform marginals of coloured cliques | 已证并通过内核重放 | `FacePalette.uniformCliqueMarginals_of_averageCodegree` |
| 4.18 | Bounded face alphabets | 已证并通过内核重放 | `FacePalette.bounded_alphabets`<br>`FacePalette.UniformCliqueMarginals.pruned` |
| 4.19 | Effective linear hypergraphs of high chromatic number | 已证并通过内核重放 | `LinearChromatic.effectiveGraph`<br>`LinearChromatic.effectiveGraph_linear`<br>`LinearChromatic.effectiveGraph_monochromatic` |
| 4.20 | Product lemma for face palettes | 已证并通过内核重放 | `SingleCoreAxis.Admissible.root_sections_forbid_tuple_exact`<br>`SingleCoreAxis.Admissible.exists_core_partition_of_regular_coordinate_exact`<br>`SingleCoreAxis.higher_face_product_selector_finite`<br>`SingleCoreAxis.admissible_of_coloured` |
| 4.21 | Realization of the product types | 已证并通过内核重放 | `CoreAxis.exists_coloured_universal_product_compiler`<br>`CoreAxis.colouredUniversalOrder`<br>`CoreAxis.colouredUniversalOrder_spec`<br>`SingleCoreAxis.universalOrder_spec` |
| 4.22 | A finite family of face palettes | 已证并通过内核重放 | `VariableFaceCatalogue.candidates`<br>`VariableFaceCatalogue.mem_candidates`<br>`VariableFaceCatalogue.candidates_nonempty`<br>`VariableFaceCatalogue.exists_exact_representation`<br>`VariableFaceCatalogue.exists_bounded_catalogue_representation`<br>`VariableFaceCatalogue.exists_rational_threshold_equivalent`<br>`VariableFaceCatalogue.familyCandidates`<br>`VariableFaceCatalogue.repeatedMember_has_two`<br>`SingleCoreAxis.computedRealizationProduct_spec` |
| 4.23 | Counting extensions of a core | 已证并通过内核重放 | `Regularity.RankHostGeometry.exists_pinned_counting_sample_at_manuscript_order`<br>`Regularity.exists_variable_pinned_face_catalogue_extraction` |
| 4.24 | Positive density of a realization | 已证并通过内核重放 | `KGraph.exists_many_dependent_fixed_core_extensions`<br>`KGraph.exists_positive_dependent_realization`<br>`Regularity.exists_variable_positive_realization` |
| 4.25 | A direct codegree construction | 已证并通过内核重放 | `Direct.graph`<br>`Direct.density_direct_eq`<br>`Direct.direct_codegree_transfer`<br>`Direct.no_joinPartition`<br>`Direct.vertex_card_zero`<br>`Direct.vertex_card_succ`<br>`Direct.graph_edges_card_succ` |
| 5.1 | Vertex--pair density transformation | 已证并通过内核重放 | `VertexPairPaletteTransfer.computedGraph`<br>`VertexPairPaletteTransfer.computedGraph_spec` |
| 5.2 | The palette characterization | 已证并通过内核重放 | `VertexPairDensity.density_eq_deficientCoordinateCapacity`<br>`Palette.exists_uniform_deficient_coordinateDegree_above`<br>`Palette.uniform_deficient_coordinateDegree_le_capacity` |
| 5.3 | Capacity of the root construction | 已证并通过内核重放 | `Palette.Hom.coordinateDegreeCapacity_le`<br>`Palette.rootCoordinateCapacity_eq_phi`<br>`ternary_phi_zero_gap`<br>`phi_mono` |
| 5.4 | Weighted repair | 已证并通过内核重放 | `Palette.effectiveRootRepairBound_spec`<br>`Palette.effectiveRootClassRepairBound`<br>`Palette.effectiveRootClassRepairBound_spec` |
| 5.5 | Forcing a root label | 已证并通过内核重放 | `Palette.root_pinning_at_manuscript_parameters`<br>`Palette.manuscriptRootPinningBudget` |
| 5.6 | Extension of the root labelling | 已证并通过内核重放 | `Palette.exists_rootClass_obstruction_at_manuscript_bound`<br>`Palette.manuscriptRootExtensionBound` |
| 5.7 | Stability of the root construction | 已证并通过内核重放 | `Palette.exists_manuscript_stable_blocks`<br>`Palette.exists_manuscript_stable_blocks_of_rootClass_hom`<br>`Palette.ManuscriptStableBlocks`<br>`manuscript_stability_mass_estimates` |
| 5.8 | Bounded obstruction | 已证并通过内核重放 | `Palette.effectiveVertexPairLocalBound`<br>`Palette.effectiveVertexPairLocalBound_obstruction`<br>`Palette.deficientCoordinateCapacity_le_one_sub_effectiveGap`<br>`Palette.exists_vertexPair_bounded_rootClass_obstruction` |
| 5.9 | Weighted product lemma | 已证并通过内核重放 | `Palette.exists_rootClass_image_factor_of_general_dense_shadow_product_hom`<br>`Palette.averageCoordinateDegree_rainbowBlowup_lower`<br>`Palette.rootClass_hom_rainbowBlowup_iff` |
| 5.10 | A degree-preserving extension | 已证并通过内核重放 | `Palette.averageGuardPrecision`<br>`Palette.averageGuardSampleSize`<br>`Palette.averageGuardDenominator`<br>`Palette.exists_induced_average_degree_guard` |
| 6.1 | Directed-incidence representation | 已证并通过内核重放 | `CherryDensity.density_eq_directed_manuscript_incidence`<br>`CherryDensity.density_le_of_manuscript_shadow_colouring` |
| 6.2 | Cherry density transformation | 已证并通过内核重放 | `ShadowCherryTransfer.computedThreshold`<br>`ShadowCherryTransfer.computedGraph`<br>`ShadowCherryTransfer.computedGraph_spec`<br>`ShadowCherryTransfer.cherry_transfer` |
| 6.3 | A count independent of the number of colours | 已证并通过内核重放 | `Cherry.exists_manuscript_evaluation_count_all_large_orders` |
| 6.4 | A counting criterion for cherry density | 已证并通过内核重放 | `CherryDensity.density_le_of_manuscript_incidence_count_seeds` |
| 6.5 | Directed supersaturation and blowups | 已证并通过内核重放 | `DirectedDensity.tendsto_finiteDensity`<br>`DirectedDensity.exists_supersaturation`<br>`Palette.homDensity_blowup_lower_finite`<br>`DirectedDensity.density_blowup_eq`<br>`DirectedDensity.singleton_density_le_of_hom` |
| 6.6 | Uniform positive counts in palettes | 已证并通过内核重放 | `CherryDensity.exists_weighted_manuscript_shadow_sum`<br>`CherryDensity.exists_weighted_face_count`<br>`CherryDensity.exists_weighted_face_sum`<br>`DirectedDensity.exists_weighted_positive_count`<br>`DirectedDensity.exists_weighted_positive_sum`<br>`Palette.homDensity_finiteSupport`<br>`Palette.homDensity_permutePositions`<br>`Palette.permutePositions_reverse_reverse` |
| 6.7 | A single forbidden directed relation | 已证并通过内核重放 | `FiniteVariableDirectedFamily.directedSingleton`<br>`FiniteVariableDirectedFamily.directedSingleton_spec`<br>`Palette.encodedDirectedSingleton`<br>`Palette.encodedDirectedSingleton_spec` |
| 6.8 | The recursive family | 已证并通过内核重放 | `DirectedNormalization.directed_join_capacity_eq_psi`<br>`DirectedNormalization.transformedFamily_specification`<br>`FiniteVariableDirectedFamily.transformed`<br>`FiniteVariableDirectedFamily.transformed_density`<br>`FiniteVariableDirectedFamily.transformed_outside` |
| 6.9 | Two large sections and a small third section | 已证并通过内核重放 | `Palette.directedProduct_cross_three`<br>`Palette.HasMinCodegree.permutePositions`<br>`Palette.Rainbow.permutePositions` |
| 6.10 | A heavy section of an independent product set | 已证并通过内核重放 | `Palette.Independent.directed_product_firstEnergy_lower`<br>`Palette.Independent.exists_directed_product_heavy_section` |
| 6.11 | Uniform sampling of complete subrelations | 原文有反例；修正版已证 | `Palette.exists_directed_complete_marginals`<br>`Palette.exists_small_complete_marginals`<br>`Palette.exists_directed_complete_marginals_bounded_order`<br>`Palette.uniform_complete_marginals_missing_order_counterexample` |
| 6.12 | Directed product lemma | 已证并通过内核重放 | `Palette.directedManuscriptRadius`<br>`Palette.DirectedManuscriptOrderConditions`<br>`Palette.directed_guarded_selector_manuscript` |
| 6.13 | Lower bound from pair labels | 已证并通过内核重放 | `CherryDensity.psi_le_density_of_pairRootDichotomy`<br>`KGraph.pairRootDichotomy_iff_not_pairRootClass` |
| 6.14 | Realization of a directed relation | 已证并通过内核重放 | `ManuscriptDirectedCompiler.graph`<br>`ManuscriptDirectedCompiler.graph_spec` |
| 6.15 | corollary | 已证并通过内核重放 | `CherrySeed.sequenceGraph`<br>`CherrySeed.explicit_cherry_sequence_spec`<br>`CherrySeed.sequenceGraph_density_first_values`<br>`CherrySeed.sequenceGraph_density_strictMono`<br>`CherrySeed.sequenceGraph_density_tendsto_one` |
| 7.1 | proposition | 已证并通过内核重放 | `psi_strictMonoOn`<br>`psi_inverse`<br>`psi_comp`<br>`psi_subfield_closure`<br>`strictMonoOn_phi`<br>`exists_unique_phi_inverse_root`<br>`phi_inverse_formula`<br>`isAlgebraic_phi_iff`<br>`phi_algebraic_degree_bounds_real` |
| 7.2 | Rational thresholds for three-graphs | 已证并通过内核重放 | `rationalTernaryParameter`<br>`rationalTernaryImage_spec`<br>`exists_rational_ternary_threshold` |
