module

public import SingletonTransfer.Regularity.HostPartitionEnergy
public import SingletonTransfer.Regularity.HierarchyFaceEncoding

/-!
# Genuine raw refinement on the fixed original host

Keeping the same outside labels and child embedding turns an actual
hierarchy-capturing face refinement into exact refinement of the patched
original-host partitions. The statement is about actual partition maps,
not only a comparison of their energies.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w z t

attribute [local instance] Classical.propDecidable

/-- Exact refinement on the injected domain extends to exact refinement
on the common host when the same outside labels are retained. -/
theorem patchPartition_factorsThrough
    {X : Type u} {Y : Type v} {A : Type w} {B : Type z} {C : Type t}
    (ι : Y ↪ X) (p : X → A) (q : Y → B) (r : Y → C)
    (hqr : q.FactorsThrough r) :
    (patchPartition ι p q).FactorsThrough (patchPartition ι p r) := by
  intro x y hxy
  by_cases hx : ∃ a, ι a = x
  · obtain ⟨a, rfl⟩ := hx
    by_cases hy : ∃ b, ι b = y
    · obtain ⟨b, rfl⟩ := hy
      simp only [patchPartition_apply] at hxy ⊢
      exact congrArg Sum.inr (hqr (Sum.inr.inj hxy))
    · rw [patchPartition_apply] at hxy
      simp only [patchPartition,
        Function.extend_apply' _ _ y hy, Function.comp_apply] at hxy
      cases hxy
  · by_cases hy : ∃ b, ι b = y
    · obtain ⟨b, rfl⟩ := hy
      rw [patchPartition_apply] at hxy
      simp only [patchPartition,
        Function.extend_apply' _ _ x hx, Function.comp_apply] at hxy
      cases hxy
    · have he : (Sum.inl (p x) : A ⊕ C) = Sum.inl (p y) := by
        simpa only [patchPartition, Function.extend_apply' _ _ x hx,
          Function.extend_apply' _ _ y hy, Function.comp_apply] using hxy
      simp only [patchPartition, Function.extend_apply' _ _ x hx,
        Function.extend_apply' _ _ y hy, Function.comp_apply]
      exact congrArg Sum.inl (Sum.inl.inj he)

/-- Keeping the actual face identifier makes fibrewise factorization a
factorization of the entire dependent family. -/
theorem sigmaLabel_factorsThrough
    {I : Type u} {X : I → Type v} {B : I → Type w} {C : I → Type z}
    (p : ∀ i, X i → B i) (q : ∀ i, X i → C i)
    (hpq : ∀ i, (p i).FactorsThrough (q i)) :
    (fun x : Sigma X => (⟨x.1, p x.1 x.2⟩ : Sigma B)).FactorsThrough
      (fun x : Sigma X => (⟨x.1, q x.1 x.2⟩ : Sigma C)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have hij : i = j := congrArg Sigma.fst h
  subst j
  have hxy : q i x = q i y := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact congrArg (Sigma.mk i) (hpq i hxy)

namespace VertexRefinement

open ComplexPartition FacePartition

variable {V : Type u} [DecidableEq V]
  {I : Type v} [Fintype I] [LinearOrder I]
  {W : I → Type w} [∀ i, Fintype (W i)]
  {B : Type z} {k : ℕ} {a : ℕ → ℕ}

omit [∀ i, Fintype (W i)] in
/-- An actual raw common face refinement is an exact refinement of the
old hierarchy patch on every original-host vertex set, including outside. -/
theorem patchHostHierarchyPartition_factors_of_captures
    (ι : Sigma W ↪ V) (outside : Finset V → B)
    (P : Labeling W (k - 1) a) (A : FacePartition k I W)
    (hA : A.CapturesHierarchy P) (hk : 0 < k) :
    (patchHostHierarchyPartition (k := k) ι outside P).FactorsThrough
      (patchHostFacePartition ι outside A.profile) := by
  apply patchPartition_factorsThrough
  exact sigmaLabel_factorsThrough _ _ (hA.profile_factors hk)

end VertexRefinement

end SingletonTransfer.Regularity
