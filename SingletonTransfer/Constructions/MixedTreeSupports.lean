module

public import SingletonTransfer.Constructions.MixedTree
public import SingletonTransfer.Constructions.LinearConstraintInjectivity

/-! # The genuine supports of root blocks and transversal constraints -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.MixedTree

variable {s n f L : ℕ}

def rootBlock (e : Fin L × Fin f ≃ Fin n) (b : RootIndex s L) :
    Finset (Fin s × Fin n) := Finset.univ.image fun v => (b.1, e (b.2, v))

def transversalSupport (x : Fin s → Fin n) : Finset (Fin s × Fin n) :=
  Finset.univ.image fun i => (i, x i)

@[simp] theorem mem_transversalSupport (x : Fin s → Fin n) (v : Fin s × Fin n) :
    v ∈ transversalSupport x ↔ v.2 = x v.1 := by
  rcases v with ⟨i, j⟩
  simp [transversalSupport, Prod.mk.injEq, eq_comm]

theorem card_transversalSupport (x : Fin s → Fin n) :
    (transversalSupport x).card = s := by
  rw [transversalSupport, Finset.card_image_of_injective]
  · exact Fintype.card_fin s
  · intro i j h
    exact congrArg Prod.fst h

theorem transversalSupport_nonempty (hs : 0 < s) (x : Fin s → Fin n) :
    (transversalSupport x).Nonempty := by
  apply Finset.card_pos.mp
  simpa only [card_transversalSupport] using hs

def transversalEquiv (x : Fin s → Fin n) : Fin s ≃ transversalSupport x where
  toFun i := ⟨(i, x i), (mem_transversalSupport x _).mpr rfl⟩
  invFun v := v.val.1
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    exact Prod.ext rfl ((mem_transversalSupport x v.val).mp v.property).symm

theorem rootBlock_inter_transversal_le_one (e : Fin L × Fin f ≃ Fin n)
    (b : RootIndex s L) (x : Fin s → Fin n) :
    ((rootBlock e b) ∩ transversalSupport x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro v hv w hw
  have hv' := Finset.mem_inter.mp hv
  have hw' := Finset.mem_inter.mp hw
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv'.1
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw'.1
  have hv1 : v.1 = b.1 := (congrArg (fun z : Fin s × Fin n => z.1) hi).symm
  have hw1 : b.1 = w.1 := congrArg (fun z : Fin s × Fin n => z.1) hj
  have hfst : v.1 = w.1 := hv1.trans hw1
  apply Prod.ext hfst
  rw [(mem_transversalSupport x v).mp hv'.2, (mem_transversalSupport x w).mp hw'.2, hfst]

theorem card_transversal_inter (x y : Fin s → Fin n) :
    ((transversalSupport x) ∩ transversalSupport y).card =
      (Finset.univ.filter fun i => x i = y i).card := by
  have heq : (transversalSupport x) ∩ transversalSupport y =
      (Finset.univ.filter fun i => x i = y i).image (fun i => (i, x i)) := by
    ext v
    simp only [Finset.mem_inter, mem_transversalSupport, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨v.1, hx.symm.trans hy, Prod.ext rfl hx.symm⟩
    · rintro ⟨i, hxy, rfl⟩
      exact ⟨rfl, hxy⟩
  rw [heq, Finset.card_image_of_injective]
  intro i j h
  exact congrArg Prod.fst h

theorem transversal_linear (R : Finset (Fin s → Fin n))
    (hR : LinearBoxHitter.IsHitter f R) (x y : R) (hxy : x ≠ y) :
    ((transversalSupport x.val) ∩ transversalSupport y.val).card ≤ 1 := by
  rw [card_transversal_inter]
  exact hR.1 x.val x.property y.val y.property (fun h => hxy (Subtype.ext h))

end SingletonTransfer.MixedTree
