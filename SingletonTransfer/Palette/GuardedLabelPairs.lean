module

public import SingletonTransfer.Palette.GuardedJoinSections
public import SingletonTransfer.Palette.DirectedGuards
public import SingletonTransfer.Weighted.PairUniqueLabels

/-! Two distinct full vertices cannot share two regular root labels. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Finset WeightedKernel Reduced.Sampling InjectionChannel

universe u v w z y
variable {I : Type u} [Fintype I] [DecidableEq I]
  {V : I → Type v} {X : I → Type w}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {κ : Type z} {C : κ → Type y} {R : Type*} [Fintype R] [DecidableEq R]
  {F : ∀ a, Palette 3 (C a)} {E : ∀ i, Palette 3 (V i)}

def JoinPartition.guardLabels (H : JoinPartition F (pi E) R) (g : ∀ i, X i → V i)
    (j : I) (L : Finset R) (r : ℝ) (v : V j) : Finset R :=
  L.filter (fun l => 128*r^2 < H.guardRootMass g j l v)

omit [Fintype R] in
theorem JoinPartition.guardLabels_intersection_card_le_one
    (H : JoinPartition F (pi E) R) (g : ∀ i, X i → V i)
    (hg : ∀ i, Function.Injective (g i)) (hR : ∀ i, (E i).Rainbow) {r ε : ℝ}
    (hr : 0 < r) (hr16 : r ≤ 1/16) (hε : 0 ≤ ε) (hεr : ε ≤ 16*r^2)
    (hP : ∀ i, (E i).GuardCompletionAtLeast (g i) ((1-r)*Fintype.card (X i)))
    (hn : ∀ i, 1 < Fintype.card (X i)) (herr : ∀ i, error (Fin 1) (X i) ≤ ε)
    (j : I) (L : Finset R) (A : R → Finset (X j))
    (hA : ∀ l ∈ L, 9*r/10 < mass (uniformWeight (X j)) (A l))
    (hhigh : ∀ l ∈ L, ∀ a ∈ A l, 3/4 ≤ H.guardRootMass g j l (g j a))
    (hdisj : ∀ l m, l ≠ m → Disjoint (A l) (A m))
    (u v : V j) (huv : u ≠ v) :
    (H.guardLabels g j L r u ∩ H.guardLabels g j L r v).card ≤ 1 := by
  classical
  let instX (i : I) : Nonempty (X i) := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hn i))
  apply Finset.card_le_one.mpr
  intro l hl m hm
  by_contra hlm
  have hl' := mem_inter.mp hl
  have hm' := mem_inter.mp hm
  have hlL : l ∈ L := (mem_filter.mp hl'.1).1
  have hmL : m ∈ L := (mem_filter.mp hm'.1).1
  let D : Finset (X j) := univ.filter (fun a => ![u,v,g j a] ∉ (E j).tuples)
  have hmissing : mass (uniformWeight (X j)) D ≤ r := by
    let N : Finset (X j) := univ.filter (fun a => ![u,v,g j a] ∈ (E j).tuples)
    have he : D = Nᶜ := by
      ext a
      simp only [D,N,mem_filter,mem_univ,true_and,mem_compl]
    rw [he,mass_compl_eq_one_sub isProbabilityWeight_uniformWeight]
    have hn' : (0 : ℝ) < Fintype.card (X j) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hn j))
    have hmass : mass (uniformWeight (X j)) N = (N.card : ℝ)/Fintype.card (X j) := by
      simp only [mass,uniformWeight,sum_const,nsmul_eq_mul,mul_one_div]
    rw [hmass]
    have hdeg : (1-r)*Fintype.card (X j) ≤ (N.card : ℝ) := by
      convert (hP j).third huv using 1
      congr 2
      ext a
      simp only [N,mem_filter,mem_univ,true_and]
    have hh := (le_div_iff₀ hn').mpr hdeg
    linarith only [hh]
  have hsub (a : X j) (ha : a ∈ A l ∪ A m) : a ∈ D := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp ha with ha | ha
    · exact (H.rootFiber_independent l).guarded_large_sections_forbid_tuple g hR hr hr16 hε hεr
        (fun i => (hP i).restricted (hg i)) hn herr j u v (g j a)
        (mem_filter.mp hl'.1).2 (mem_filter.mp hl'.2).2 (hhigh l hlL a ha)
    · exact (H.rootFiber_independent m).guarded_large_sections_forbid_tuple g hR hr hr16 hε hεr
        (fun i => (hP i).restricted (hg i)) hn herr j u v (g j a)
        (mem_filter.mp hm'.1).2 (mem_filter.mp hm'.2).2 (hhigh m hmL a ha)
  have hunion : mass (uniformWeight (X j)) (A l ∪ A m) =
      mass (uniformWeight (X j)) (A l)+mass (uniformWeight (X j)) (A m) := by
    exact Finset.sum_union (hdisj l m hlm)
  have hbound := (mass_mono isProbabilityWeight_uniformWeight.1 hsub).trans hmissing
  rw [hunion] at hbound
  linarith only [hbound,hA l hlL,hA m hmL,hr]

end SingletonTransfer.Palette
