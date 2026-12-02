module

public import SingletonTransfer.Regularity.ComplexRefinementFibers
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Actual common refinements of multilayer labelings

Pairing the old labels on every face gives a common refinement with the
product alphabet at each rank. Its complete-profile cells and lower
boundaries are the actual intersections of the two old ones. Unused labels
are retained, so the construction also covers empty alphabets and clusters.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  {s : ℕ} {a b c : ℕ → ℕ}

/-- Independent profile pairs are exactly profiles for the product alphabets. -/
def profileProdEquiv (a b : ℕ → ℕ) :
    Profile I s a × Profile I s b ≃ Profile I s (fun j => a j * b j) where
  toFun p X := finProdFinEquiv (p.1 X, p.2 X)
  invFun p := (fun X => (finProdFinEquiv.symm (p X)).1,
    fun X => (finProdFinEquiv.symm (p X)).2)
  left_inv p := by
    apply Prod.ext <;> funext X <;> simp only [Equiv.symm_apply_apply]
  right_inv p := by
    funext X
    exact finProdFinEquiv.apply_symm_apply (p X)

/-- Store both actual labels on every selected face. -/
def Labeling.product (P : Labeling V s a) (Q : Labeling V s b) :
    Labeling V s (fun j => a j * b j) where
  label X x := finProdFinEquiv (P.label X x, Q.label X x)

theorem Labeling.product_refines_left (P : Labeling V s a) (Q : Labeling V s b) :
    (P.product Q).Refines P := by
  intro X x y h
  exact congrArg Prod.fst (finProdFinEquiv.injective h)

theorem Labeling.product_refines_right (P : Labeling V s a) (Q : Labeling V s b) :
    (P.product Q).Refines Q := by
  intro X x y h
  exact congrArg Prod.snd (finProdFinEquiv.injective h)

/-- A labeling remembering both old labelings also remembers their product. -/
theorem Labeling.Refines.product {P : Labeling V s a} {Q : Labeling V s b}
    {R : Labeling V s c} (hRP : R.Refines P) (hRQ : R.Refines Q) :
    R.Refines (P.product Q) := by
  intro X x y h
  change finProdFinEquiv (P.label X x, Q.label X x) =
    finProdFinEquiv (P.label X y, Q.label X y)
  rw [hRP X h, hRQ X h]

@[simp] theorem ofAssignment_product (P : Labeling V s a) (Q : Labeling V s b)
    (x : ∀ i, V i) :
    ofAssignment (P.product Q) x =
      profileProdEquiv a b (ofAssignment P x, ofAssignment Q x) := rfl

/-- Product refinement multiplies the exact number of formal profiles. -/
theorem card_profile_product (I : Type u) [Fintype I] (s : ℕ)
    (a b : ℕ → ℕ) :
    Fintype.card (Profile I s (fun j => a j * b j)) =
      Fintype.card (Profile I s a) * Fintype.card (Profile I s b) := by
  rw [← Fintype.card_congr (profileProdEquiv (I := I) (s := s) a b)]
  exact Fintype.card_prod _ _

/-- A product refinement preserves the single-label unary convention. -/
theorem product_unary_eq_one (ha : a 1 = 1) (hb : b 1 = 1) :
    a 1 * b 1 = 1 := by rw [ha, hb, mul_one]

/-- Any uniform bounds on the two old alphabets multiply pointwise. -/
theorem product_alphabet_le {A B : ℕ} (ha : ∀ j, a j ≤ A) (hb : ∀ j, b j ≤ B)
    (j : ℕ) : a j * b j ≤ A * B := Nat.mul_le_mul (ha j) (hb j)

variable [∀ i, Fintype (V i)]

/-- The common-refinement fiber is the actual intersection of the two old fibers. -/
theorem fiber_product_eq_inter (P : Labeling V s a) (Q : Labeling V s b)
    (p : Profile I s a) (q : Profile I s b) :
    fiber (P.product Q) (profileProdEquiv a b (p, q)) = fiber P p ∩ fiber Q q := by
  ext x
  rw [mem_fiber, ofAssignment_product, Finset.mem_inter, mem_fiber, mem_fiber,
    (profileProdEquiv a b).injective.eq_iff, Prod.mk.injEq]

/-- Product labels retain the actual intersections on every index set. -/
theorem relation_product_eq_inter (P : Labeling V s a) (Q : Labeling V s b)
    (p : Profile I s a) (q : Profile I s b) (X : Finset I) :
    relation (P.product Q) (profileProdEquiv a b (p, q)) X =
      relation P p X ∩ relation Q q X := by
  ext x
  simp only [mem_relation, Finset.mem_inter]
  constructor
  · intro h
    constructor
    · intro Y hYX
      exact congrArg Prod.fst (finProdFinEquiv.injective (h Y hYX))
    · intro Y hYX
      exact congrArg Prod.snd (finProdFinEquiv.injective (h Y hYX))
  · rintro ⟨hp, hq⟩ Y hYX
    change finProdFinEquiv (P.label Y _, Q.label Y _) = finProdFinEquiv (p Y, q Y)
    rw [hp Y hYX, hq Y hYX]

/-- The corresponding lower boundaries intersect exactly as well. -/
theorem lowerDomain_product_eq_inter (P : Labeling V s a) (Q : Labeling V s b)
    (p : Profile I s a) (q : Profile I s b) (X : Finset I) :
    lowerDomain (relation (P.product Q) (profileProdEquiv a b (p, q))) X =
      lowerDomain (relation P p) X ∩ lowerDomain (relation Q q) X := by
  ext x
  simp only [mem_lowerDomain_relation_iff, Finset.mem_inter]
  constructor
  · intro h
    constructor
    · intro Y hYX hcard
      exact congrArg Prod.fst (finProdFinEquiv.injective (h Y hYX hcard))
    · intro Y hYX hcard
      exact congrArg Prod.snd (finProdFinEquiv.injective (h Y hYX hcard))
  · rintro ⟨hp, hq⟩ Y hYX hcard
    change finProdFinEquiv (P.label Y _, Q.label Y _) = finProdFinEquiv (p Y, q Y)
    rw [hp Y hYX hcard, hq Y hYX hcard]

end SingletonTransfer.Regularity.ComplexPartition
