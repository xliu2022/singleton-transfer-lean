module

import Solution
import Lean.Compiler.NoncomputableAttr

/-! Inspect transitive axioms and check that the six registered definitions are executable. -/

open Lean Elab Command

#print axioms SingletonTransfer.Registry.ordinary_transfer
#print axioms SingletonTransfer.Registry.uniform_transfer
#print axioms SingletonTransfer.Registry.vertex_pair_transfer
#print axioms SingletonTransfer.Registry.rational_transfer
#print axioms SingletonTransfer.Registry.cherry_transfer
#print axioms SingletonTransfer.Registry.bound
#print axioms SingletonTransfer.Registry.ordinaryGraph
#print axioms SingletonTransfer.Registry.uniformGraph
#print axioms SingletonTransfer.Registry.vertexPairGraph
#print axioms SingletonTransfer.Registry.rationalGraph
#print axioms SingletonTransfer.Registry.cherryGraph

run_cmd do
  let env ← getEnv
  for name in [``SingletonTransfer.Registry.bound, ``SingletonTransfer.Registry.ordinaryGraph,
      ``SingletonTransfer.Registry.uniformGraph, ``SingletonTransfer.Registry.vertexPairGraph,
      ``SingletonTransfer.Registry.rationalGraph, ``SingletonTransfer.Registry.cherryGraph] do
    unless env.contains name do throwError "Missing finite construction {name}"
    if isNoncomputable env name then throwError "Noncomputable finite construction {name}"
    logInfo m!"computable: {name}"
