module

public import SingletonTransfer.Palette.GuardedSections
public import SingletonTransfer.Weighted.RootPartitionFibers

/-! Literal root sections of a join partition, including sections at vertices outside the guard. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z y
variable {I : Type u} [Fintype I] [DecidableEq I]
  {V : I → Type v} {X : I → Type w}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {κ : Type z} {C : κ → Type y} {R : Type*} [Fintype R] [DecidableEq R]
  {F : ∀ a, Palette 3 (C a)} {E : ∀ i, Palette 3 (V i)}

def guardedProductEmbedding (E : ∀ i, Palette 3 (V i))
    (g : ∀ i, X i → V i) (hg : ∀ i, Function.Injective (g i)) :
    Embedding (pi (fun i => (E i).clone (g i))) (pi E) where
  toFun x i := g i (x i)
  injective := by
    intro x y h
    funext i
    exact hg i (congrArg (fun z => z i) h)
  map_tuple := by
    intro t ht
    exact mem_pi.mpr (fun i => mem_clone.mp ((mem_pi.mp ht) i))

def JoinPartition.guardColor (H : JoinPartition F (pi E) R) (g : ∀ i, X i → V i)
    (x : ∀ i, X i) : Option R := H.color (fun i => g i (x i))

def JoinPartition.guardRootMass (H : JoinPartition F (pi E) R) (g : ∀ i, X i → V i)
    (i : I) (l : R) (v : V i) : ℝ :=
  mass (piWeight (fun j : {j : I // j ≠ i} => uniformWeight (X j.val)))
    (guardedSection (RootPartition.fiber H.color l) g i v)

omit [Fintype R] in
theorem JoinPartition.rootFiber_independent (H : JoinPartition F (pi E) R) (l : R) :
    (pi E).Independent (RootPartition.fiber H.color l) := by
  intro t ht hall
  exact H.independent l t ht (fun j => (RootPartition.mem_fiber H.color l (t j)).mp (hall j))

omit [Fintype R] in
theorem JoinPartition.guardFiber_independent (H : JoinPartition F (pi E) R)
    (g : ∀ i, X i → V i) (l : R) :
    (pi (fun i => (E i).clone (g i))).Independent (RootPartition.fiber (H.guardColor g) l) := by
  have he : guardedRestriction (RootPartition.fiber H.color l) g =
      RootPartition.fiber (H.guardColor g) l := by
    ext x
    simp only [mem_guardedRestriction,RootPartition.mem_fiber,JoinPartition.guardColor]
  rw [← he]
  exact (H.rootFiber_independent l).guardedRestriction g

omit [∀ i, DecidableEq (X i)] [Fintype R] in
theorem JoinPartition.guardRootMass_at_guard [∀ i, Nonempty (X i)]
    (H : JoinPartition F (pi E) R) (g : ∀ i, X i → V i) (i : I) (l : R) (a : X i) :
    H.guardRootMass g i l (g i a) =
      coordinateMean (fun j => uniformWeight (X j))
        (indicator (RootPartition.fiber (H.guardColor g) l)) i a := by
  unfold JoinPartition.guardRootMass
  rw [guardedSection_at_guard,mass_coordinateSection (fun _ => isProbabilityWeight_uniformWeight)]
  have he : guardedRestriction (RootPartition.fiber H.color l) g =
      RootPartition.fiber (H.guardColor g) l := by
    ext x
    simp only [mem_guardedRestriction,RootPartition.mem_fiber,JoinPartition.guardColor]
  rw [he]

omit [∀ i, DecidableEq (X i)] [Fintype R] in
theorem JoinPartition.guardRootMass_nonneg [∀ i, Nonempty (X i)]
    (H : JoinPartition F (pi E) R) (g : ∀ i, X i → V i) (i : I) (l : R) (v : V i) :
    0 ≤ H.guardRootMass g i l v :=
  mass_nonneg (isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight)).1 _

omit [∀ i, DecidableEq (X i)] in
theorem JoinPartition.guardRootMass_sum_le [∀ i, Nonempty (X i)]
    (H : JoinPartition F (pi E) R) (g : ∀ i, X i → V i) (i : I) (v : V i) :
    ∑ l, H.guardRootMass g i l v ≤ 1 := by
  let χ (z : ∀ j : {j : I // j ≠ i}, X j.val) := H.color (guardedPoint g i v z)
  have he (l : R) : guardedSection (RootPartition.fiber H.color l) g i v =
      RootPartition.fiber χ l := by
    ext z
    simp only [mem_guardedSection,RootPartition.mem_fiber,χ]
  simp only [JoinPartition.guardRootMass,he]
  have h := RootPartition.data_mass_add_root_masses χ
    (isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight))
  have hn := mass_nonneg (isProbabilityWeight_pi
    (fun j : {j : I // j ≠ i} => isProbabilityWeight_uniformWeight (V := X j.val))).1
    (RootPartition.data χ)
  linarith only [h,hn]

theorem JoinPartition.guardRootMass_sum_eq_bad [∀ i, Nonempty (X i)]
    (H : JoinPartition F (pi E) R) (g : ∀ i, X i → V i) (i : I) (v : V i) :
    ∑ l, H.guardRootMass g i l v =
      mass (piWeight (fun j : {j : I // j ≠ i} => uniformWeight (X j.val)))
        (univ.filter (fun z => H.color (guardedPoint g i v z) ≠ none)) := by
  let χ (z : ∀ j : {j : I // j ≠ i}, X j.val) := H.color (guardedPoint g i v z)
  have he (l : R) : guardedSection (RootPartition.fiber H.color l) g i v =
      RootPartition.fiber χ l := by
    ext z
    simp only [mem_guardedSection,RootPartition.mem_fiber,χ]
  have hb : univ.filter (fun z => H.color (guardedPoint g i v z) ≠ none) =
      (RootPartition.data χ)ᶜ := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_compl,RootPartition.mem_data,χ]
  simp only [JoinPartition.guardRootMass,he,hb]
  rw [mass_compl_eq_one_sub (isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight))]
  have h := RootPartition.data_mass_add_root_masses χ
    (isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight))
  linarith only [h]

end SingletonTransfer.Palette
