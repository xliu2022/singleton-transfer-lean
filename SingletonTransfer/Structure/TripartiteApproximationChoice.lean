module

public import SingletonTransfer.Structure.TripartiteRealization

/-!
# One actual optimal tripartition for each finite triple system

The number of original edges excluded by a complete tripartite target is
minimized over the finite set of all three-color labels.  A constant label
exists even for an empty vertex set.  This choice turns separate eventual
epsilon-witnesses into one sequence of actual labels whose normalized
excluded-edge count tends to zero.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The actual original edges excluded by a proposed complete tripartition. -/
def tripartiteBadCount (G : KGraph 3 V) (label : V → Fin 3) : ℕ :=
  (G.edges \ (tripartiteGraph label).edges).card

theorem exists_min_tripartiteBadCount (G : KGraph 3 V) :
    ∃ label : V → Fin 3, ∀ other : V → Fin 3,
      tripartiteBadCount G label ≤ tripartiteBadCount G other := by
  obtain ⟨label, _, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (V → Fin 3)) (tripartiteBadCount G)
    ⟨(fun _ => 0), Finset.mem_univ _⟩
  exact ⟨label, fun other => hmin other (Finset.mem_univ _)⟩

/-- A fixed choice of a genuine minimizing three-color label. -/
def optimalTripartiteLabel (G : KGraph 3 V) : V → Fin 3 :=
  Classical.choose (exists_min_tripartiteBadCount G)

theorem optimalTripartiteLabel_min (G : KGraph 3 V) (other : V → Fin 3) :
    tripartiteBadCount G (optimalTripartiteLabel G) ≤ tripartiteBadCount G other :=
  Classical.choose_spec (exists_min_tripartiteBadCount G) other

theorem optimalTripartiteLabel_min_sdiff (G : KGraph 3 V) (other : V → Fin 3) :
    (G.edges \ (tripartiteGraph (optimalTripartiteLabel G)).edges).card ≤
      (G.edges \ (tripartiteGraph other).edges).card :=
  optimalTripartiteLabel_min G other

/-- Normalization is by the ambient order cubed, as in the stability count. -/
def tripartiteBadFraction (G : KGraph 3 V) (label : V → Fin 3) : ℝ :=
  (tripartiteBadCount G label : ℝ) / (Fintype.card V : ℝ)^3

theorem tripartiteBadFraction_nonneg (G : KGraph 3 V) (label : V → Fin 3) :
    0 ≤ tripartiteBadFraction G label := by
  unfold tripartiteBadFraction
  positivity

theorem optimalTripartiteLabel_min_fraction (G : KGraph 3 V) (other : V → Fin 3) :
    tripartiteBadFraction G (optimalTripartiteLabel G) ≤ tripartiteBadFraction G other := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast optimalTripartiteLabel_min G other)
    (by positivity)

/-- Finite minimization selects one label before any tolerance is specified.
The conclusion needs no order-divergence or positive-order assumption. -/
theorem tendsto_optimalTripartite_badFraction
    (N : ℕ → ℕ) (G : ∀ j, KGraph 3 (Fin (N j)))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ label : Fin (N j) → Fin 3, tripartiteBadFraction (G j) label ≤ ε) :
    Tendsto (fun j => tripartiteBadFraction (G j) (optimalTripartiteLabel (G j)))
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun j => ha.trans_le (tripartiteBadFraction_nonneg _ _)
  · intro b hb
    filter_upwards [h (b / 2) (by linarith)] with j hj
    obtain ⟨label, hlabel⟩ := hj
    exact ((optimalTripartiteLabel_min_fraction (G j) label).trans hlabel).trans_lt (by linarith)

/-- The same selection theorem stated only in actual edge sets and orders. -/
theorem tendsto_optimalTripartite_sdiff_fraction
    (N : ℕ → ℕ) (G : ∀ j, KGraph 3 (Fin (N j)))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ label : Fin (N j) → Fin 3,
        ((G j).edges \ (tripartiteGraph label).edges).card / (N j : ℝ)^3 ≤ ε) :
    Tendsto (fun j =>
      (((G j).edges \ (tripartiteGraph (optimalTripartiteLabel (G j))).edges).card : ℝ) /
        (N j : ℝ)^3) atTop (𝓝 0) := by
  simpa only [tripartiteBadFraction, tripartiteBadCount, Fintype.card_fin] using
    tendsto_optimalTripartite_badFraction N G
      (by simpa only [tripartiteBadFraction, tripartiteBadCount, Fintype.card_fin] using h)

end SingletonTransfer.Structure
