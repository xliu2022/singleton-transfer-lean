module

public import SingletonTransfer.Regularity.TypeMapTests

/-!
# Exact regularity transport along locally injective type maps

Actual relation sizes, lower-domain sizes and every permitted union test
are preserved by the assignment bijection. Consequently relative regularity
pulls back without changing densities, errors or test counts.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

attribute [local instance] Classical.propDecidable

/-- Finite bijections preserve the actual relative density. -/
theorem relativeDensity_image_equiv {A : Type u} {B : Type v}
    [DecidableEq A] [DecidableEq B] (e : A ≃ B) (E S : Finset A) :
    relativeDensity (E.image e) (S.image e) = relativeDensity E S := by
  rw [relativeDensity, ← Finset.image_inter E S e.injective,
    Finset.card_image_of_injective _ e.injective,
    Finset.card_image_of_injective _ e.injective]
  rfl

/-- A finite bijection transports relative regularity whenever it carries
the permitted target tests back to permitted source tests. -/
theorem RegularOn.image_equiv {A : Type u} {B : Type v}
    [DecidableEq A] [DecidableEq B] {E Ω : Finset A}
    {test : Finset A → Prop} {test' : Finset B → Prop} {d δ : ℝ}
    (h : RegularOn E Ω test d δ) (e : A ≃ B)
    (htest : ∀ S, test' S → test (S.image e.symm)) :
    RegularOn (E.image e) (Ω.image e) test' d δ := by
  intro S hS hSΩ hlarge
  have hback : (S.image e.symm).image e = S := by
    rw [Finset.image_image]
    have he : (fun b => e (e.symm b)) = id := funext e.apply_symm_apply
    change S.image (fun b => e (e.symm b)) = S
    rw [he, Finset.image_id]
  have hcard : (S.image e.symm).card = S.card :=
    Finset.card_image_of_injective _ e.symm.injective
  have hsub : S.image e.symm ⊆ Ω := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp ha
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.mp (hSΩ hb)
    rw [← hab, ← hcb, Equiv.symm_apply_apply]
    exact hc
  have hlarge' : δ * (Ω.card : ℝ) ≤ (S.image e.symm).card := by
    rw [hcard]
    simpa only [Finset.card_image_of_injective _ e.injective] using hlarge
  have hh := h (S.image e.symm) (htest S hS) hsub hlarge'
  rw [← hback, relativeDensity_image_equiv]
  exact hh

namespace PartiteComplex

open LocalVertices FacePartition

variable {I : Type u} {J : Type w} [LinearOrder I] [LinearOrder J]
  [DecidableEq I] [DecidableEq J]
  {V : I → Type v} [∀ i, Fintype (V i)] {k q : ℕ} {d δ : ℝ}

/-- The fixed-rank form of regularity transport. Global identification of
types outside the selected face is unrestricted. -/
theorem regularOn_pullbackRelations_face (hk : 0 < k) (f : J → I)
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (e : Face k J)
    (hf : Set.InjOn f (↑e.val : Set J))
    (hreg : RegularOn (R (e.val.image f)) (lowerDomain R (e.val.image f))
      (FaceTest q (imageFace f e hf)) d δ) :
    RegularOn (pullbackRelations f R e.val) (lowerDomain (pullbackRelations f R) e.val)
      (FaceTest q e) d δ := by
  rw [lowerDomain_pullbackRelations f R e.val hf]
  exact hreg.image_equiv (pullEquiv f e.val hf)
    (fun S hS => hS.image_pullEquiv_symm hk f e hf)

/-- Relative regularity pulls back to every nonempty face on which the
type map is injective, with no change of parameters. -/
theorem regularOn_pullbackRelations (f : J → I)
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (X : Finset J)
    (hf : Set.InjOn f (↑X : Set J)) (hX : 0 < X.card)
    (hreg : RegularOn (R (X.image f)) (lowerDomain R (X.image f))
      (FaceTest q (⟨X.image f, rfl⟩ : Face (X.image f).card I)) d δ) :
    RegularOn (pullbackRelations f R X) (lowerDomain (pullbackRelations f R) X)
      (FaceTest q (⟨X, rfl⟩ : Face X.card J)) d δ := by
  have hreg' : ∀ (m : ℕ) (hm : (X.image f).card = m),
      RegularOn (R (X.image f)) (lowerDomain R (X.image f))
        (FaceTest q (⟨X.image f, hm⟩ : Face m I)) d δ := by
    intro m hm
    subst m
    exact hreg
  exact regularOn_pullbackRelations_face hX f R (⟨X, rfl⟩ : Face X.card J) hf
    (hreg' X.card (Finset.card_image_of_injOn hf))

end PartiteComplex
end SingletonTransfer.Regularity
