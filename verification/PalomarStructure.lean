module

import StructureSolution
import Lean.Compiler.NoncomputableAttr

/-! Inspect the axioms of both structural theorems and their two selected
definitions, and verify that the integer threshold has executable code. -/

open Lean Elab Command

#print axioms SingletonTransfer.StructureRegistry.structural_transfer
#print axioms SingletonTransfer.StructureRegistry.stability_spectrum
#print axioms SingletonTransfer.StructureRegistry.threshold
#print axioms SingletonTransfer.StructureRegistry.target

run_cmd do
  let env ← getEnv
  let name := ``SingletonTransfer.StructureRegistry.threshold
  unless env.contains name do throwError "Missing structural threshold"
  if isNoncomputable env name then throwError "Noncomputable structural threshold"
  logInfo m!"computable: {name}"
