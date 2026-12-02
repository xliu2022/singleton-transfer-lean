module

public import SingletonTransfer
public import Lean.Compiler.NoncomputableAttr

/-! Verify the compiler's computability metadata for the actual finite
construction APIs. This does not evaluate their potentially enormous outputs. -/

@[expose] public section

open Lean Elab Command

run_cmd do
  let names : List Name := [
    ``SingletonTransfer.rationalSingletonAlgorithm,
    ``SingletonTransfer.ThreeTestTransfer.algorithm,
    ``SingletonTransfer.ShadowCherryTransfer.computedGraph,
    ``SingletonTransfer.VertexPairPaletteTransfer.computedGraph,
    ``SingletonTransfer.CoreAxis.colouredUniversalOrder,
    ``SingletonTransfer.SingleCoreAxis.computedAuxiliaryOrder,
    ``SingletonTransfer.SingleCoreAxis.computedAuxiliaryType,
    ``SingletonTransfer.SingleCoreAxis.computedAuxiliaryCells,
    ``SingletonTransfer.SingleCoreAxis.computedRealization,
    ``SingletonTransfer.SingleCoreAxis.computedRealizationProduct,
    ``SingletonTransfer.VariableFaceCatalogue.candidates,
    ``SingletonTransfer.VariableFaceCatalogue.familyCandidates,
    ``SingletonTransfer.VariableFaceCatalogue.familyPalette,
    ``SingletonTransfer.DirectedPhysicalCompiler.liftMultiplicity,
    ``SingletonTransfer.DirectedPhysicalCompiler.liftedPalette,
    ``SingletonTransfer.DirectedPhysicalCompiler.order,
    ``SingletonTransfer.DirectedPhysicalCompiler.colours,
    ``SingletonTransfer.DirectedPhysicalCompiler.graph,
    ``SingletonTransfer.DirectedPhysicalCompiler.projection,
    ``SingletonTransfer.DirectedPhysicalCompiler.colouring,
    ``SingletonTransfer.DirectedPhysicalCompiler.shadowColouring,
    ``SingletonTransfer.ManuscriptDirectedCompiler.order,
    ``SingletonTransfer.ManuscriptDirectedCompiler.graph,
    ``SingletonTransfer.ManuscriptDirectedCompiler.colouring,
    ``SingletonTransfer.Cherry.EvaluationModel.reverseRelations,
    ``SingletonTransfer.F32.star,
    ``SingletonTransfer.F32.doubleCliqueFour,
    ``SingletonTransfer.F32.cyclicTripartite]
  let env ← getEnv
  for name in names do
    if isNoncomputable env name then
      throwError "Finite construction is marked noncomputable: {name}"
    unless env.contains name do
      throwError "Finite construction is absent: {name}"
    logInfo m!"computable: {name}"
