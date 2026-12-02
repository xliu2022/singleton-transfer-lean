module

public import SingletonTransfer.Regularity.HostColourRepair

/-!
# Transporting arbitrary regular source colours to absorbed boundaries

An actual hierarchy-capturing face partition has exactly the same realized
fibres as its absorbed hierarchy. Hence regularity of any prescribed colour
family on its polyads gives the filtered source regularity required by the
next-rank approximation. No particular repair operation is assumed.
Empty profiles are included, and no profile-volume lower bound is needed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {k t c : ℕ} {a : ℕ → ℕ}

/-- All regular polyad colours become regular filtered source colours on
every actual absorbed local fibre, including an unrealized profile. -/
theorem regularOn_colour_absorbed_fiber
    (P : Labeling V (k - 1) a) (Q : FacePartition k I V)
    (ht : ∀ X, Q.size X ≤ t) (hQ : Q.CapturesHierarchy P) (hk : 2 ≤ k)
    (g : ∀ e : Face k I, LocalVertices V e.val → Fin c)
    (q : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hregular : ∀ e p j,
      RegularOn (labelCell (g e) j) (Q.cell e p) (FacePartition.FaceTest q e)
        (relativeDensity (labelCell (g e) j) (Q.cell e p)) δ)
    (e : Face k I) (p : Profile e.val (k - 1) (absorbedAlphabet a k t))
    (j : Fin c) :
    RegularOn
      ((fiber ((P.absorbFacePartition Q ht).restrict e.val) p).filter
        (fun x => g e x = j))
      (fiber ((P.absorbFacePartition Q ht).restrict e.val) p)
      (FacePartition.FaceTest q e)
      (relativeDensity
        ((fiber ((P.absorbFacePartition Q ht).restrict e.val) p).filter
          (fun x => g e x = j))
        (fiber ((P.absorbFacePartition Q ht).restrict e.val) p)) δ := by
  have hD : (fun x y : LocalVertices V e.val => Fintype.decidablePiFintype x y) =
      (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  have hreg : RegularOn (labelCell (g e) j)
      (fiber ((P.absorbFacePartition Q ht).restrict e.val) p)
      (FacePartition.FaceTest q e)
      (relativeDensity (labelCell (g e) j)
        (fiber ((P.absorbFacePartition Q ht).restrict e.val) p)) δ := by
    by_cases hp : (fiber ((P.absorbFacePartition Q ht).restrict e.val) p).Nonempty
    · obtain ⟨z, hz⟩ := exists_cell_eq_fiber_absorbFacePartition P Q ht hQ hk e p hp
      rw [hz]
      exact hregular e z j
    · have hemp := Finset.not_nonempty_iff_eq_empty.mp hp
      rw [hemp]
      intro B _ hB _
      have hBempty : B = ∅ := Finset.subset_empty.mp hB
      simp only [hBempty, relativeDensity_empty, sub_self, abs_zero]
      exact hδ
  simpa only [hD] using regularOn_filter_colour_of_regularOn
    (g e) j (fiber ((P.absorbFacePartition Q ht).restrict e.val) p)
    (FacePartition.FaceTest q e) δ hreg

/-- Coherent global profiles give the same actual source regularity in the
relation notation accepted by decoded rank extension. -/
theorem regularOn_colour_absorbed_relation
    (P : Labeling V (k - 1) a) (Q : FacePartition k I V)
    (ht : ∀ X, Q.size X ≤ t) (hQ : Q.CapturesHierarchy P) (hk : 2 ≤ k)
    (g : ∀ e : Face k I, LocalVertices V e.val → Fin c)
    (q : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hregular : ∀ e p j,
      RegularOn (labelCell (g e) j) (Q.cell e p) (FacePartition.FaceTest q e)
        (relativeDensity (labelCell (g e) j) (Q.cell e p)) δ)
    (e : Face k I) (p : Profile I (k - 1) (absorbedAlphabet a k t))
    (j : Fin c) :
    RegularOn
      ((relation (P.absorbFacePartition Q ht) p e.val).filter (fun x => g e x = j))
      (relation (P.absorbFacePartition Q ht) p e.val) (FacePartition.FaceTest q e)
      (relativeDensity
        ((relation (P.absorbFacePartition Q ht) p e.val).filter (fun x => g e x = j))
        (relation (P.absorbFacePartition Q ht) p e.val)) δ := by
  simpa only [fiber_restrict_eq_relation] using
    regularOn_colour_absorbed_fiber P Q ht hQ hk g q hδ hregular e
      (restrictProfile p e.val) j

end SingletonTransfer.Regularity.ComplexPartition
