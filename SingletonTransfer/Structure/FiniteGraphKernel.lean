module

public import SingletonTransfer.Structure.TemplateKernel
public import SingletonTransfer.Structure.SamplingProfileRealization

/-!
# Every finite hypergraph has an exact genuine kernel representation

The original finite vertices carry the uniform probability law.  The
kernel is the actual edge indicator and retains all proper-subset
coordinates in its domain.  There is no collision approximation: every
finite homomorphism density agrees exactly, including maps that identify
nonadjacent source vertices.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory Palette WeightedKernel KGraph
open scoped BigOperators

variable {k n : ℕ}

def finiteGraphTemplate (G : KGraph k (Fin n)) (hn : 0 < n) : FiniteWeightedTemplate k where
  classCount := n
  palette := G.toPalette
  symmetric := G.toPalette_symmetric
  weight := uniformFinWeight n
  positive _ := by
    unfold uniformFinWeight
    exact one_div_pos.mpr (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)
  sum_one := (isProbabilityWeight_uniformFinWeight hn).2

theorem finiteGraphTemplate_homDensity (G : KGraph k (Fin n)) (hn : 0 < n)
    (A : FiniteGraph k) :
    (finiteGraphTemplate G hn).kernel.homDensity (finiteGraphTemplate G hn).measure A.2 =
      finiteHomDensity A G :=
  (finiteGraphTemplate G hn).kernel_homDensity A.2

theorem finiteGraphTemplate_profile (G : KGraph k (Fin n)) (hn : 0 < n) :
    (finiteGraphTemplate G hn).kernel.homProfile (finiteGraphTemplate G hn).measure =
      finiteHomProfile G hn := by
  funext A
  apply Subtype.ext
  exact finiteGraphTemplate_homDensity G hn A

theorem finiteGraphTemplate_edgeDensity (G : KGraph k (Fin n)) (hn : 0 < n) :
    (finiteGraphTemplate G hn).kernel.edgeDensity (finiteGraphTemplate G hn).measure =
      G.uniformValue := by
  rw [← Hypergraphon.homDensity_edgeGraph]
  exact (finiteGraphTemplate_homDensity G hn (edgeTest k)).trans
    (finiteHomDensity_edgeTest G)

theorem finiteGraphTemplate_value (G : KGraph k (Fin n)) (hn : 0 < n)
    (x : Hypergraphon.Coordinates k (Fin k) (Fin n)) :
    (finiteGraphTemplate G hn).kernel.value x =
      if KGraph.tupleEdge x.1 ∈ G.edges then 1 else 0 := by
  change (if x.1 ∈ G.toPalette.tuples then (1 : ℝ) else 0) = _
  by_cases h : KGraph.tupleEdge x.1 ∈ G.edges
  · have h' : x.1 ∈ G.toPalette.tuples := mem_toPalette.mpr h
    simp only [ite_eq_left h, ite_eq_left h']
  · have h' : x.1 ∉ G.toPalette.tuples := fun ht => h (mem_toPalette.mp ht)
    simp only [ite_eq_right h, ite_eq_right h']

end SingletonTransfer.Structure
