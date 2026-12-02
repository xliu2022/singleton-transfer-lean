module

public import SingletonTransfer.Regularity.RankThreeReducedEmbedding

/-!
# Coherent relations for lifting with a fixed lower profile

The chosen lower profile is retained on every proper face. Replacing just
the source-rank relations by original host edges inside that profile leaves
all lower boundaries unchanged. Genuine full-profile realizability makes
the lower regularity hypotheses unconditional on those same relations.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open PartiteComplex LocalVertices ComplexPartition FacePartition

universe u v

attribute [local instance] Classical.propDecidable

namespace PartiteComplex

variable {I : Type u} [DecidableEq I] {V : I → Type v} [∀ i, Fintype (V i)]

/-- Replace only the stated top rank by the supplied actual source relation. -/
def withTopRelations (k : ℕ)
    (R H : ∀ Y : Finset I, Finset (LocalVertices V Y)) (Y : Finset I) :
    Finset (LocalVertices V Y) := if Y.card = k then H Y else R Y

/-- Every proper boundary through the top rank remains exactly the old one. -/
theorem lowerDomain_withTopRelations (k : ℕ)
    (R H : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (X : Finset I) (hX : X.card ≤ k) :
    lowerDomain (withTopRelations k R H) X = lowerDomain R X := by
  ext x
  rw [mem_lowerDomain, mem_lowerDomain]
  constructor <;> intro h Y hYX hY hYXcard
  · have hne : Y.card ≠ k := by omega
    simpa only [withTopRelations, ite_eq_right hne] using h Y hYX hY hYXcard
  · have hne : Y.card ≠ k := by omega
    simpa only [withTopRelations, ite_eq_right hne] using h Y hYX hY hYXcard

end PartiteComplex

namespace ComplexPartition

variable {I : Type u} [Fintype I] {V : I → Type v} [∀ i, Fintype (V i)]
  {s : ℕ} {a : ℕ → ℕ}

/-- A realizing full assignment supplies every actual lower boundary up
to the first rank above the hierarchy. -/
theorem lowerDomain_nonempty_of_fiber_nonempty
    (P : Labeling V s a) (p : Profile I s a) (X : Finset I)
    (hX : X.card ≤ s + 1) (hp : (fiber P p).Nonempty) :
    (lowerDomain (relation P p) X).Nonempty := by
  rw [fiber_eq_globalDomain] at hp
  obtain ⟨x, hx⟩ := hp
  refine ⟨globalRestrict x X,
    globalRestrict_mem_lowerDomain (relation P p) (completeFaces s) X ?_ hx⟩
  intro Y _ hY hYX
  exact (mem_completeFaces s Y).mpr ⟨hY, by omega⟩

variable [∀ i, Nonempty (V i)]

/-- Unique unary labels give exact density one against every finite test. -/
theorem regularOn_singleton_relation
    (P : Labeling V s a) (p : Profile I s a) (ha1 : a 1 = 1)
    (X : Finset I) (hX : X.card = 1) (test : Finset (LocalVertices V X) → Prop)
    {η : ℝ} (hη : 0 < η) :
    RegularOn (relation P p X) (lowerDomain (relation P p) X) test 1 η := by
  rw [relation_singleton_eq_univ P p ha1 hX,
    lowerDomain_eq_univ_of_card_le_one _ hX.le]
  apply DiscrepancyOn.regularOn (hΩ := Finset.univ_nonempty) (hδ := hη)
  intro B _ _
  simp only [discrepancy, Finset.univ_inter, one_mul, sub_self, abs_zero]
  positivity

end ComplexPartition

end SingletonTransfer.Regularity
