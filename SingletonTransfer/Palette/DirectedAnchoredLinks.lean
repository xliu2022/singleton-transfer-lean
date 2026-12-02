module

public import SingletonTransfer.Palette.DirectedPairs
public import SingletonTransfer.Weighted.UniformInjectionExtension
public import SingletonTransfer.Weighted.UniformDirectedKernel

/-! Genuine directed links on the complement of a fixed anchor, with both row
and column degree inherited from the original ordered completion minima. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open TestSystem InjectionChannel Finset WeightedKernel Reduced.Sampling

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

omit [Fintype V] [DecidableEq V] in
theorem completeTuple_pair_first (x y z : V) :
    completeTuple (0 : Fin 3) (![y,z] ∘ (finSuccAboveEquiv (0 : Fin 3)).symm) x = ![x,y,z] := by
  funext i
  fin_cases i <;> rfl

omit [Fintype V] [DecidableEq V] in
theorem completeTuple_pair_middle (x y z : V) :
    completeTuple (1 : Fin 3) (![x,z] ∘ (finSuccAboveEquiv (1 : Fin 3)).symm) y = ![x,y,z] := by
  funext i
  fin_cases i <;> rfl

theorem remaining_one_ne (a : Fin 1 ↪ V) (x : remaining a) : x.val ≠ a 0 := by
  intro he
  exact (mem_sdiff.mp x.property).2 (Finset.mem_image.mpr ⟨0,mem_univ _,he.symm⟩)

theorem mem_remaining_one (a : Fin 1 ↪ V) {x : V} (hx : x ≠ a 0) : x ∈ remaining a := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro h
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
  have hj : j = 0 := Subsingleton.elim _ _
  exact hx (he.symm.trans (congrArg a hj))

theorem card_filter_remaining (a : Fin 1 ↪ V) (R : V → Prop)
    (hR : ∀ x, R x → x ∈ remaining a) :
    (univ.filter (fun x : remaining a => R x.val)).card = (univ.filter R).card := by
  apply card_bij (fun x _ => x.val)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro x _ y _ h
    exact Subtype.ext h
  · intro x hx
    exact ⟨⟨x,hR x (mem_filter.mp hx).2⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,rfl⟩

def directedLink (P : Palette 3 V) (a : Fin 1 ↪ V) : remaining a → remaining a → Prop :=
  fun x y => ![x.val,y.val,a 0] ∈ P.tuples

theorem directedLink_row_card (P : Palette 3 V) (hR : P.Rainbow)
    (a : Fin 1 ↪ V) (x : remaining a) :
    (univ.filter (P.directedLink a x)).card = (P.completionPairSet 1 ![x.val,a 0]).card := by
  have he : P.completionPairSet 1 ![x.val,a 0] =
      univ.filter (fun y => ![x.val,y,a 0] ∈ P.tuples) := by
    ext y
    simp only [completionPairSet,mem_completionSet,completeTuple_pair_middle,
      mem_filter,mem_univ,true_and]
  rw [he]
  apply card_bij (fun y _ => y.val)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
  · intro y _ z _ h
    exact Subtype.ext h
  · intro y hy
    have hy' := (mem_filter.mp hy).2
    have hrem : y ∈ remaining a := by
      apply mem_remaining_one a
      intro hybad
      have h := hR _ hy' (a₁ := (1 : Fin 3)) (a₂ := 2) (by simpa using hybad)
      norm_num at h
    exact ⟨⟨y,hrem⟩,mem_filter.mpr ⟨mem_univ _,hy'⟩,rfl⟩

theorem directedLink_column_card (P : Palette 3 V) (hR : P.Rainbow)
    (a : Fin 1 ↪ V) (y : remaining a) :
    (univ.filter (fun x => P.directedLink a x y)).card =
      (P.completionPairSet 0 ![y.val,a 0]).card := by
  have he : P.completionPairSet 0 ![y.val,a 0] =
      univ.filter (fun x => ![x,y.val,a 0] ∈ P.tuples) := by
    ext x
    simp only [completionPairSet,mem_completionSet,completeTuple_pair_first,
      mem_filter,mem_univ,true_and]
  rw [he]
  apply card_bij (fun x _ => x.val)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro x _ z _ h
    exact Subtype.ext h
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    have hrem : x ∈ remaining a := by
      apply mem_remaining_one a
      intro hxbad
      have h := hR _ hx' (a₁ := (0 : Fin 3)) (a₂ := 2) (by simpa using hxbad)
      norm_num at h
    exact ⟨⟨x,hrem⟩,mem_filter.mpr ⟨mem_univ _,hx'⟩,rfl⟩

theorem HasMinCodegree.directedLink_degrees {P : Palette 3 V} {d : ℝ}
    (hP : P.HasMinCodegree d) (hR : P.Rainbow) (a : Fin 1 ↪ V) :
    (∀ x, d ≤ ((univ.filter (P.directedLink a x)).card : ℝ)) ∧
      ∀ y, d ≤ ((univ.filter (fun x => P.directedLink a x y)).card : ℝ) := by
  constructor
  · intro x
    rw [directedLink_row_card P hR]
    exact hP 1 _ (((injective_pair_iff x.val (a 0)).mpr (remaining_one_ne a x)).comp
      (finSuccAboveEquiv (1 : Fin 3)).symm.injective)
  · intro y
    rw [directedLink_column_card P hR]
    exact hP 0 _ (((injective_pair_iff y.val (a 0)).mpr (remaining_one_ne a y)).comp
      (finSuccAboveEquiv (0 : Fin 3)).symm.injective)

theorem HasMinCodegree.exists_directedLink_kernel {P : Palette 3 V} {r : ℝ}
    (hP : P.HasMinCodegree ((1-r)*Fintype.card V)) (hR : P.Rainbow)
    (hr : 0 < r) (hr3 : r ≤ 1/3) (hn : 1 < Fintype.card V) (a : Fin 1 ↪ V) :
    ∃ K : remaining a → remaining a → ℝ,
      (∀ x y, 0 ≤ K x y) ∧ Supported (P.directedLink a) K ∧
      DoublyStochastic (uniformWeight (remaining a)) K ∧
      MeanZeroBound (uniformWeight (remaining a)) K (3*r) := by
  let instRem : Nonempty (remaining a) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,card_remaining,Fintype.card_fin]
    omega)
  have hcard : (Fintype.card (remaining a) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Fintype.card_subtype_le (fun x => x ∈ remaining a)
  have hscale := mul_le_mul_of_nonneg_left hcard (show 0 ≤ 1-r by linarith only [hr3])
  obtain ⟨hrow,hcol⟩ := hP.directedLink_degrees hR a
  exact exists_uniform_directed_mixingKernel (P.directedLink a) hr hr3
    (fun x => hscale.trans (hrow x)) (fun y => hscale.trans (hcol y))

end SingletonTransfer.Palette
