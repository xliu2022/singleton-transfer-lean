module

public import SingletonTransfer.Regularity.ComplexDomains
public import SingletonTransfer.Regularity.PartiteSupport

/-!
# Lower complex domains are actual clique domains

For coherent face relations, imposing all proper nonempty subfaces is
equivalent to imposing the codimension-one faces. Every smaller face lies
in one of these larger faces. The resulting local domain therefore has
exactly the usual unordered clique count in the supported lower graph.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- In a coherent system, the lower domain of a face of size at least two
is exactly the clique domain of its codimension-one relations. -/
theorem lowerDomain_eq_cliqueDomain
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (hcoherent : ∀ Y, R Y ⊆ lowerDomain R Y)
    (X : Finset I) (hX : 2 ≤ X.card) :
    lowerDomain R X =
      LocalVertices.cliqueDomain (fun Z : Face (X.card - 1) I => R Z.val) X := by
  ext a
  rw [mem_lowerDomain, LocalVertices.mem_cliqueDomain]
  constructor
  · intro ha Z hZX
    exact ha Z.val hZX (by rw [Z.property]; omega) (by rw [Z.property]; omega)
  · intro ha Y hYX hY hYcard
    have hnot : ¬ X ⊆ Y := by
      intro hXY
      have hcard := Finset.card_le_card hXY
      omega
    obtain ⟨v, hvX, hvY⟩ := Finset.not_subset.mp hnot
    let Z : Face (X.card - 1) I := ⟨X.erase v, Finset.card_erase_of_mem hvX⟩
    have hZX : Z.val ⊆ X := Finset.erase_subset v X
    have hYZ : Y ⊆ Z.val := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun hyv => hvY (hyv ▸ hy), hYX hy⟩
    have haZ := ha Z hZX
    by_cases heq : Y = Z.val
    · subst Y
      exact haZ
    · have hcard : Y.card < Z.val.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hYZ, heq⟩)
      have h := (mem_lowerDomain R Z.val _).mp (hcoherent Z.val haZ)
        Y hYZ hY hcard
      rw [LocalVertices.restrict_restrict] at h
      exact h

variable [Fintype I]

/-- For top size at least three, the local lower complex domain maps onto
the full actual clique graph of the supported lower relation system. -/
theorem image_lowerDomain_eq_cliqueGraph
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (hcoherent : ∀ Y, R Y ⊆ lowerDomain R Y)
    (X : Finset I) (hX : 3 ≤ X.card) :
    (lowerDomain R X).image LocalVertices.toEdge =
      ((partiteGraph (restrictRelations
        (fun Z : Face (X.card - 1) I => R Z.val) X)).cliqueGraph X.card).edges := by
  rw [lowerDomain_eq_cliqueDomain R hcoherent X (by omega)]
  exact image_cliqueDomain_restricted _ X (by omega) (by omega)

/-- Local lower-domain assignments count the genuine unordered cliques once. -/
theorem card_lowerDomain_eq_card_cliqueGraph
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (hcoherent : ∀ Y, R Y ⊆ lowerDomain R Y)
    (X : Finset I) (hX : 3 ≤ X.card) :
    (lowerDomain R X).card =
      ((partiteGraph (restrictRelations
        (fun Z : Face (X.card - 1) I => R Z.val) X)).cliqueGraph X.card).edges.card := by
  rw [← image_lowerDomain_eq_cliqueGraph R hcoherent X hX,
    Finset.card_image_of_injective _ LocalVertices.toEdge_injective]

end SingletonTransfer.Regularity.PartiteComplex
