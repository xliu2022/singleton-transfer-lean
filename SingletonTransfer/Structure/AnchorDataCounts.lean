module

public import SingletonTransfer.Structure.PairMomentPattern
public import SingletonTransfer.Structure.JoinLabelMatching
public import SingletonTransfer.Palette.HomDensityWeights

/-!
# Actual homomorphism counts inside the recovered data region

All source vertices, including isolated ones, are required to lie in the data
region.  The normalization uses the ambient order, as in the finite recovery
loss.  An explicit equivalence identifies these functions with homomorphisms
to the actual induced data graph.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v w
variable {k : ℕ} {U : Type u} {V : Type v} {I : Type w}
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

def dataHomFunctions (Q : KGraph k U) (G : KGraph k V) (label : V → Option I) :
    Finset (U → V) :=
  (Palette.homFunctions Q.toPalette G.toPalette).filter (fun f => ∀ u, label (f u) = none)

@[simp] theorem mem_dataHomFunctions (Q : KGraph k U) (G : KGraph k V)
    (label : V → Option I) (f : U → V) :
    f ∈ dataHomFunctions Q G label ↔
      (∀ e ∈ Q.edges, e.image f ∈ G.edges) ∧ ∀ u, label (f u) = none := by
  simp only [dataHomFunctions, Finset.mem_filter, mem_homFunctions_toPalette_iff]

def dataHomMass (Q : KGraph k U) (G : KGraph k V) (label : V → Option I) : ℝ :=
  ((dataHomFunctions Q G label).card : ℝ) / (Fintype.card V : ℝ) ^ Fintype.card U

theorem dataHomMass_nonneg (Q : KGraph k U) (G : KGraph k V) (label : V → Option I) :
    0 ≤ dataHomMass Q G label := by unfold dataHomMass; positivity

theorem dataHomMass_le_one (Q : KGraph k U) (G : KGraph k V) (label : V → Option I) :
    dataHomMass Q G label ≤ 1 := by
  have hc : (dataHomFunctions Q G label).card ≤ (Fintype.card V) ^ Fintype.card U := by
    simpa only [Fintype.card_fun] using Finset.card_le_univ (dataHomFunctions Q G label)
  apply div_le_one_of_le₀
  · exact_mod_cast hc
  · positivity

/-- Forgetting the subtype is an exact bijection of actual homomorphism sets. -/
def dataHomEquiv (Q : KGraph k U) (G : KGraph k V) (label : V → Option I) :
    Palette.homFunctions Q.toPalette (G.induce (labelFiber label none)).toPalette ≃
      dataHomFunctions Q G label where
  toFun f := ⟨fun u => (f.1 u).1, by
    apply (mem_dataHomFunctions Q G label _).mpr
    constructor
    · intro e he
      have hf := (mem_homFunctions_toPalette_iff Q
        (G.induce (labelFiber label none)) f.1).mp f.2 e he
      simpa only [mem_edges_induce, Finset.image_image, Function.comp_def] using hf
    · intro u
      exact (Finset.mem_filter.mp (f.1 u).2).2⟩
  invFun f := ⟨fun u => ⟨f.1 u, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((mem_dataHomFunctions Q G label f.1).mp f.2).2 u⟩⟩, by
    apply (mem_homFunctions_toPalette_iff Q (G.induce (labelFiber label none)) _).mpr
    intro e he
    rw [mem_edges_induce, Finset.image_image]
    exact ((mem_dataHomFunctions Q G label f.1).mp f.2).1 e he⟩
  left_inv f := by apply Subtype.ext; funext u; rfl
  right_inv f := by apply Subtype.ext; rfl

theorem card_dataHomFunctions (Q : KGraph k U) (G : KGraph k V)
    (label : V → Option I) :
    (dataHomFunctions Q G label).card =
      (Palette.homFunctions Q.toPalette (G.induce (labelFiber label none)).toPalette).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (dataHomEquiv Q G label)).symm

/-- Normalize the induced data graph on its actual vertex type. -/
def dataHomDensity (Q : KGraph k U) (G : KGraph k V) (label : V → Option I) : ℝ :=
  (Palette.homFunctions Q.toPalette (G.induce (labelFiber label none)).toPalette).card /
    ((labelFiber label none).card : ℝ) ^ Fintype.card U

theorem dataHomMass_eq_dataHomDensity (Q : KGraph k U) (G : KGraph k V)
    (label : V → Option I) (hD : 0 < (labelFiber label none).card) :
    dataHomMass Q G label =
      ((labelFiber label none).card / (Fintype.card V : ℝ)) ^ Fintype.card U *
        dataHomDensity Q G label := by
  have hDr : ((labelFiber label none).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  rw [dataHomMass, card_dataHomFunctions, dataHomDensity, div_pow]
  field_simp

end SingletonTransfer.KGraph
