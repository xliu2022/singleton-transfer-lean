module

public import SingletonTransfer.Regularity.InitialVertexPartitionBounds
public import SingletonTransfer.Regularity.RankEquitability
public import SingletonTransfer.Regularity.RankRegularity

/-!
# The complete initial hierarchy on the retained vertex blocks

One label on every face gives the complete crossing relation. Its actual
cells and boundaries are full, its cells are exactly equitable, and it is
regular at every positive error. Applied to an initial vertex partition,
this is the initial family used before strengthened regularization.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v

attribute [local instance] Classical.propDecidable

namespace ComplexPartition

open PartiteComplex

variable {I : Type u} [Fintype I] (V : I → Type v) (s : ℕ)

/-- The deterministic complete hierarchy has the unique label on every face. -/
def completeLabeling : Labeling V s (fun _ => 1) where
  label := fun _ _ => 0

@[simp] theorem completeLabeling_label (X : ↥(completeFaces (I := I) s))
    (x : LocalVertices V X.val) : (completeLabeling V s).label X x = 0 := rfl

variable [∀ i, Fintype (V i)]

@[simp] theorem relation_completeLabeling (p : Profile I s (fun _ => 1)) (X : Finset I) :
    relation (completeLabeling V s) p X = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  apply (mem_relation _ _ _ _).mpr
  intro Y _
  exact Subsingleton.elim _ _

@[simp] theorem lowerDomain_completeLabeling (p : Profile I s (fun _ => 1))
    (X : Finset I) : lowerDomain (relation (completeLabeling V s) p) X = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  apply (mem_lowerDomain _ _ _).mpr
  intro Y _ _ _
  rw [relation_completeLabeling]
  exact Finset.mem_univ _

@[simp] theorem fiber_completeLabeling (p : Profile I s (fun _ => 1)) :
    fiber (completeLabeling V s) p = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  apply (mem_fiber _ _ _).mpr
  funext Y
  exact Subsingleton.elim _ _

omit [∀ i, Fintype (V i)] in
theorem card_completeProfile : Fintype.card (Profile I s (fun _ => 1)) = 1 := by
  rw [card_profile]
  simp

theorem equitableCells_completeLabeling : EquitableCells (completeLabeling V s) := by
  intro p X _
  rw [relation_completeLabeling, lowerDomain_completeLabeling]
  simp only [equitableTarget, Nat.div_one, Nat.mod_one, Nat.not_lt_zero, ite_false,
    Nat.add_zero]

/-- The positive-error condition excludes empty tests on a nonempty boundary;
empty boundaries are already excluded by `RegularCells` itself. -/
theorem regularCells_completeLabeling (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 < δ j) :
    RegularCells (completeLabeling V s) q δ := by
  intro p X hX hXs hΩ
  have hδX : 0 < δ X.card := hδ X.card (Finset.mem_Icc.mpr ⟨hX, hXs⟩)
  rw [lowerDomain_completeLabeling] at hΩ
  rw [relation_completeLabeling, lowerDomain_completeLabeling]
  simp only [Nat.cast_one, inv_one]
  apply DiscrepancyOn.regularOn (hΩ := hΩ) (hδ := hδX)
  intro B _ _
  simp only [discrepancy, Finset.univ_inter, one_mul, sub_self, abs_zero]
  positivity

end ComplexPartition

namespace InitialVertexPartition

open ComplexPartition PartiteComplex

variable {X : Type u} {C : Type v} [Fintype X] [Fintype C] [DecidableEq X]
    {S : Finset X} {f : X → C} {h : ℕ}

/-- The actual initial blocks carry the complete hierarchy at every chosen rank. -/
def completeHierarchy (P : InitialVertexPartition S f h) (s : ℕ) :
    Labeling P.VertexClass s (fun _ => 1) := completeLabeling P.VertexClass s

theorem completeHierarchy_equitableCells (P : InitialVertexPartition S f h) (s : ℕ) :
    EquitableCells (P.completeHierarchy s) := equitableCells_completeLabeling _ _

theorem completeHierarchy_regularCells (P : InitialVertexPartition S f h) (s : ℕ)
    (q : Finset (Fin P.count) → ℕ) (δ : ℕ → ℝ)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 < δ j) :
    RegularCells (P.completeHierarchy s) q δ := regularCells_completeLabeling _ _ q δ hδ

theorem completeHierarchy_relation (P : InitialVertexPartition S f h) (s : ℕ)
    (p : Profile (Fin P.count) s (fun _ => 1)) (Y : Finset (Fin P.count)) :
    relation (P.completeHierarchy s) p Y = Finset.univ := by
  ext x
  simp only [completeHierarchy, relation_completeLabeling, Finset.mem_univ]

theorem completeHierarchy_lowerDomain (P : InitialVertexPartition S f h) (s : ℕ)
    (p : Profile (Fin P.count) s (fun _ => 1)) (Y : Finset (Fin P.count)) :
    lowerDomain (relation (P.completeHierarchy s) p) Y = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  apply (mem_lowerDomain _ _ _).mpr
  intro Z _ _ _
  rw [P.completeHierarchy_relation]
  exact Finset.mem_univ _

theorem completeHierarchy_fiber (P : InitialVertexPartition S f h) (s : ℕ)
    (p : Profile (Fin P.count) s (fun _ => 1)) :
    fiber (P.completeHierarchy s) p = Finset.univ := by
  ext x
  simp only [completeHierarchy, fiber_completeLabeling, Finset.mem_univ]

/-- The unique profile has its full exact product volume. -/
theorem completeHierarchy_card_fiber (P : InitialVertexPartition S f h) (s : ℕ)
    (p : Profile (Fin P.count) s (fun _ => 1)) :
    (fiber (P.completeHierarchy s) p).card = h ^ P.count := by
  rw [P.completeHierarchy_fiber, Finset.card_univ, Fintype.card_pi]
  simp [P.card_vertexClass]

theorem completeHierarchy_fiber_nonempty (P : InitialVertexPartition S f h) (s : ℕ)
    (p : Profile (Fin P.count) s (fun _ => 1)) :
    (fiber (P.completeHierarchy s) p).Nonempty := by
  apply Finset.card_pos.mp
  rw [P.completeHierarchy_card_fiber]
  exact Nat.pow_pos P.size_pos

theorem completeHierarchy_relation_nonempty (P : InitialVertexPartition S f h) (s : ℕ)
    (p : Profile (Fin P.count) s (fun _ => 1)) (Y : Finset (Fin P.count)) :
    (relation (P.completeHierarchy s) p Y).Nonempty := by
  let : ∀ i, Nonempty (P.VertexClass i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [P.card_vertexClass]; exact P.size_pos)
  rw [P.completeHierarchy_relation]
  exact Finset.univ_nonempty

end InitialVertexPartition

end SingletonTransfer.Regularity
