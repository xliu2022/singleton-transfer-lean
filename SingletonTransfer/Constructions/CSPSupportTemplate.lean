module

public import SingletonTransfer.Regularity.UnarySelectedProfiles
public import SingletonTransfer.Regularity.UnaryCellAtomBounds
public import SingletonTransfer.Constructions.CSPLocalSatisfiability
public import SingletonTransfer.Constructions.CSPLinearSatisfiability
public import SingletonTransfer.Constructions.CSPOrderedEmbedding

/-!
# The actual coarse support constraint system

A template clause is a distinct active coarse profile whose selected fine
cell has positive prescribed density of the actual host clause relation.
Its genuine linear lift embeds into the host by relative rectangle
regularity. Local satisfiability of that host therefore makes the support
template satisfiable.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open scoped BigOperators
open Regularity Regularity.UnaryPartition WeightedKernel Reduced.Sampling

universe u v
attribute [local instance] Classical.propDecidable

variable {k : ℕ} {V : Type u} [Fintype V] {L : Type v}

/-- All actual dense selected profiles, retaining their forbidden assignments. -/
def supportTemplate (H : System k V L) (P Q : UnaryPartition V)
    (κ τ : ℝ) (b : Fin P.size → Fin Q.size) : System k (Fin P.size) L where
  relations ℓ := (P.goodProfiles (Fin k) κ).filter fun a =>
    τ ≤ relativeDensity (H.relations ℓ) (labelCell (Q.profile (Fin k)) (b ∘ a))
  injective := by
    intro ℓ a ha
    exact ((P.mem_goodProfiles κ a).mp (Finset.mem_filter.mp ha).1).1

@[simp] theorem mem_supportTemplate (H : System k V L) (P Q : UnaryPartition V)
    (κ τ : ℝ) (b : Fin P.size → Fin Q.size) (ℓ : Fin k → L) (a : Fin k → Fin P.size) :
    a ∈ (supportTemplate H P Q κ τ b).relations ℓ ↔
      a ∈ P.goodProfiles (Fin k) κ ∧
      τ ≤ relativeDensity (H.relations ℓ) (labelCell (Q.profile (Fin k)) (b ∘ a)) := by
  simp only [supportTemplate, Finset.mem_filter]

variable {q : ℕ} [Nonempty V]

/-- The actual linear lift of the support template embeds into the actual
host once the explicit counting and collision budget is positive. -/
theorem exists_supportTemplate_lift_embedding (hk : 0 < k)
    (H : System k V (Fin q)) (P Q : UnaryPartition V)
    {κ τ α δ : ℝ} (b : Fin P.size → Fin Q.size)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hlarge : ∀ a, α ≤ Q.labelMass (b a))
    (hreg : ∀ ℓ a, a ∈ P.goodProfiles (Fin k) κ →
      RegularOn (H.relations ℓ) (labelCell (Q.profile (Fin k)) (b ∘ a))
        RectangleTest (relativeDensity (H.relations ℓ)
          (labelCell (Q.profile (Fin k)) (b ∘ a))) δ)
    (hbudget : ((P.size * liftOrder k P.size q : ℕ) : ℝ)^2 *
      (1 / (α * Fintype.card V)) <
      τ ^ Fintype.card (ActualClause (linearLift (supportTemplate H P Q κ τ b))) -
        (Fintype.card (ActualClause (linearLift (supportTemplate H P Q κ τ b))) : ℝ) * δ) :
    ∃ f : (Fin P.size × Fin (liftOrder k P.size q)) ↪ V,
      (linearLift (supportTemplate H P Q κ τ b)).Hom H f := by
  let T := supportTemplate H P Q κ τ b
  let D := linearLift T
  let μ : (Fin P.size × Fin (liftOrder k P.size q)) → V → ℝ :=
    fun j => Q.cellWeight (b j.1)
  have hcell a : (labelCell Q.label (b a)).Nonempty :=
    Q.cell_nonempty_of_labelMass_pos (b a) (hα.trans_le (hlarge a))
  have hμ j : Palette.IsProbabilityWeight (μ j) :=
    Q.isProbabilityWeight_cellWeight (b j.1) (hcell j.1)
  have hmax j v : μ j v ≤ 1 / (α * Fintype.card V) :=
    Q.cellWeight_le_of_labelMass_ge (b j.1) hα (hlarge j.1) v
  have hR (c : ActualClause D) (Z : Fin k → Finset V) :
      τ * mass (piWeight (fun i => μ (c.val.2 i))) (Fintype.piFinset Z) - δ ≤
        mass (piWeight (fun i => μ (c.val.2 i)))
          (H.relations c.val.1 ∩ Fintype.piFinset Z) := by
    let a : Fin k → Fin P.size := fun i => (c.val.2 i).1
    have ha : a ∈ T.relations c.val.1 := linearLift_hom T _ _ c.property
    obtain ⟨hag, hd⟩ := (mem_supportTemplate H P Q κ τ b _ a).mp ha
    have hr := Q.regularOn_cellWeight_lower (b ∘ a) (H.relations c.val.1)
      (fun i => hcell (a i)) hδ (hreg c.val.1 a hag) Z
    have hm : 0 ≤ mass (piWeight (fun i => Q.cellWeight ((b ∘ a) i)))
        (Fintype.piFinset Z) :=
      mass_nonneg (fun x => Finset.prod_nonneg fun i _ => Q.cellWeight_nonneg (b (a i)) (x i)) _
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hd hm) δ).trans hr
  have hb : (0 : ℝ) ≤ 1 / (α * Fintype.card V) :=
    div_nonneg zero_le_one (mul_nonneg hα.le (Nat.cast_nonneg _))
  obtain ⟨f, hf, _⟩ := exists_ordered_linear_embedding hk D H (linearLift_isLinear T)
    μ hμ hτ0 hτ1 hδ hb hmax hR (by
      simpa only [Fintype.card_prod, Fintype.card_fin] using hbudget)
  exact ⟨f, hf⟩

/-- Bounded local satisfiability forces the actual coarse template to be
satisfiable, using a genuine injective lifted embedding. -/
theorem supportTemplate_satisfiable (hk : 0 < k) (hq : 0 < q)
    (H : System k V (Fin q)) (P Q : UnaryPartition V)
    {κ τ α δ : ℝ} (b : Fin P.size → Fin Q.size)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hlarge : ∀ a, α ≤ Q.labelMass (b a))
    (hreg : ∀ ℓ a, a ∈ P.goodProfiles (Fin k) κ →
      RegularOn (H.relations ℓ) (labelCell (Q.profile (Fin k)) (b ∘ a))
        RectangleTest (relativeDensity (H.relations ℓ)
          (labelCell (Q.profile (Fin k)) (b ∘ a))) δ)
    {M : ℕ} (hlocal : H.LocallySatisfiable M)
    (hsize : P.size * liftOrder k P.size q ≤ M)
    (hbudget : ((P.size * liftOrder k P.size q : ℕ) : ℝ)^2 *
      (1 / (α * Fintype.card V)) <
      τ ^ Fintype.card (ActualClause (linearLift (supportTemplate H P Q κ τ b))) -
        (Fintype.card (ActualClause (linearLift (supportTemplate H P Q κ τ b))) : ℝ) * δ) :
    (supportTemplate H P Q κ τ b).Satisfiable := by
  obtain ⟨f, hf⟩ := exists_supportTemplate_lift_embedding hk H P Q b
    hτ0 hτ1 hα hδ hlarge hreg hbudget
  exact (linearLift_satisfiable_iff hq _).mp (hlocal.of_hom
    (by simpa only [Fintype.card_prod, Fintype.card_fin] using hsize) hf)

end SingletonTransfer.FiniteCSP
