module

public import SingletonTransfer.Palette.CoreFaceRealization

/-! # Reading a consistent coordinate profile as a literal realization edge -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreFacePalette

open Finset

universe u v w z

variable {s : ℕ} {B : Type u} {A : Type v} {U : Type w}
  [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
  [Fintype U] [DecidableEq U] {C : ProperFace (s + 1) A → Type z}

omit [Fintype B] [Fintype A] [Fintype U] [DecidableEq U] in
theorem image_sumMap (E : Finset (B ⊕ U)) (type : U → A) :
    E.image (Sum.map id type) = E.toLeft.disjSum (E.toRight.image type) := by
  rw [← E.toLeft_disjSum_toRight]
  ext x
  cases x <;> simp [eq_comm]

theorem realization_edge_of_profile (P : CoreFacePalette s B A C)
    (type : U → A) (labels : Finset U → FacePalette.Profile C)
    (E : Finset (B ⊕ U)) (hcard : E.card = s + 1) (p : FacePalette.Profile C)
    (hp : E.image (Sum.map id type) ∈ (P.profileGraph p).edges)
    (hlabels : ∀ S ⊆ E.toRight, 2 ≤ S.card → labels S = p) :
    E ∈ (P.realizationGraph type labels).edges := by
  classical
  rw [image_sumMap] at hp
  rcases (P.mem_profileGraph p _).mp hp with ⟨S, hS, he⟩ | ⟨S, hS, he⟩ | ⟨S, a, ha, he⟩
  · have hleft : E.toLeft = S := by simpa only [toLeft_disjSum] using congrArg Finset.toLeft he.symm
    have hright : E.toRight = ∅ := by
      have hh : E.toRight.image type = ∅ := by
        simpa only [toRight_disjSum] using congrArg Finset.toRight he.symm
      exact image_eq_empty.mp hh
    apply (P.mem_realizationGraph type labels E).mpr
    exact Or.inl ⟨S, hS, eq_disjSum_iff.mpr ⟨hleft, hright⟩⟩
  · have hleft : E.toLeft = ∅ := by simpa only [toLeft_disjSum] using congrArg Finset.toLeft he.symm
    have hright : E.toRight.image type = S := by simpa only [toRight_disjSum] using congrArg Finset.toRight he.symm
    apply (P.mem_realizationGraph type labels E).mpr
    refine Or.inr (Or.inl ⟨E.toRight, ?_, eq_disjSum_iff.mpr ⟨hleft, rfl⟩⟩)
    apply (P.aux.mem_realizationGraph type labels E.toRight).mpr
    refine ⟨?_, p, hright.symm ▸ hS, ?_⟩
    · have hc := E.card_toLeft_add_card_toRight
      rw [hleft, card_empty, zero_add, hcard] at hc
      exact hc
    · intro J T hT ht
      have hc : 2 ≤ T.card := J.property.1.trans (ht ▸ card_image_le (s := T) (f := type))
      exact congrFun (hlabels T hT hc) J
  · have hleft : E.toLeft = S.val := by simpa only [toLeft_disjSum] using congrArg Finset.toLeft he.symm
    have hright : E.toRight.image type = {a} := by simpa only [toRight_disjSum] using congrArg Finset.toRight he.symm
    have hc : E.toRight.card = 1 := by
      have hh := E.card_toLeft_add_card_toRight
      rw [hleft, S.property, hcard] at hh
      omega
    obtain ⟨u, hu⟩ := card_eq_one.mp hc
    have htu : type u = a := by simpa only [hu, image_singleton, singleton_inj] using hright
    apply (P.mem_realizationGraph type labels E).mpr
    exact Or.inr (Or.inr ⟨S, u, htu.symm ▸ ha, eq_disjSum_iff.mpr ⟨hleft, hu⟩⟩)

end SingletonTransfer.CoreFacePalette
