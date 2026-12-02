module

public import SingletonTransfer.Constructions.CherrySeedTree
public import SingletonTransfer.Theorems.EffectivePairFaceCompiler
public import SingletonTransfer.Density.CherryCompilerBounds

/-! A complete executable physical sequence at every root level, with
exact density expressed in terms of the original K₅³ cherry seed. -/

@[expose] public section

namespace SingletonTransfer.CherrySeed

def sequenceOrder (r : ℕ) : ℕ :=
  (treePalette r).pairFaceCompilerOrder (fun _ : Unit => KGraph.cliqueFive)
    (by decide) (fun _ => KGraph.cliqueFive_edges_nonempty)
    (treePalette_nonempty r) (treePalette_outside_faceFamily r)

def sequenceGraph (r : ℕ) : KGraph 3 (Fin (sequenceOrder r)) :=
  (treePalette r).pairFaceCompiler (fun _ : Unit => KGraph.cliqueFive)
    (by decide) (fun _ => KGraph.cliqueFive_edges_nonempty)
    (treePalette_nonempty r) (treePalette_outside_faceFamily r)

theorem sequenceGraph_spec (r : ℕ) :
    (sequenceGraph r).edges.Nonempty ∧
      CherryDensity.density (fun _ : Unit => sequenceGraph r) =
        psi r (CherryDensity.density (fun _ : Unit => KGraph.cliqueFive)) ∧
      KGraph.fullPairRootDichotomy (fun _ : Unit => KGraph.cliqueFive) (sequenceGraph r) r ∧
      KGraph.pairRootDichotomy (fun _ : Unit => KGraph.cliqueFive) (sequenceGraph r) r := by
  have hH := (treePalette r).pairFaceCompiler_edges_nonempty
    (fun _ : Unit => KGraph.cliqueFive) (by decide) (fun _ => KGraph.cliqueFive_edges_nonempty)
    (treePalette_nonempty r) (treePalette_outside_faceFamily r)
  have hlabels := (treePalette r).pairFaceCompiler_dichotomy
    (fun _ : Unit => KGraph.cliqueFive) (by decide) (fun _ => KGraph.cliqueFive_edges_nonempty)
    (treePalette_nonempty r) (treePalette_outside_faceFamily r)
  refine ⟨hH,le_antisymm ?_ ?_,hlabels,hlabels.to_pairRootDichotomy⟩
  · have hupper := CherryDensity.density_le_of_faceColouring (sequenceGraph r) hH
      (treePalette r).palette (treePalette_nonempty r) (treePalette_rainbow r)
      ((treePalette r).pairFaceCompiler_colouring (fun _ : Unit => KGraph.cliqueFive)
        (by decide) (fun _ => KGraph.cliqueFive_edges_nonempty)
        (treePalette_nonempty r) (treePalette_outside_faceFamily r))
    rw [treePalette_density,← cliqueFive_cherry_eq_directed] at hupper
    exact hupper
  · exact CherryDensity.psi_le_density_of_fullPairRootDichotomy
      (fun _ : Unit => KGraph.cliqueFive) (fun _ => KGraph.cliqueFive_edges_nonempty)
      (sequenceGraph r) hH r hlabels

theorem psi_one_third (r : ℕ) : psi r (1/3) = (2*(r : ℝ)+1)/(2*r+3) := by
  have hden : (2 : ℝ)*r+3 ≠ 0 := ne_of_gt (by positivity)
  have hbase : 1+(r : ℝ)*(1-1/3) ≠ 0 :=
    ne_of_gt (psi_denominator_pos r (by norm_num : (1/3 : ℝ) ≤ 1))
  unfold psi
  field_simp
  ring

end SingletonTransfer.CherrySeed
