module

public import SingletonTransfer.Regularity.ComplexCounting
public import SingletonTransfer.Regularity.ComplexRegularity

/-!
# Using the requested clique tests in complex counting

A single face-intersection test can be repeated to give any positive
number of tests. Thus regularity at a requested positive test count
supplies the one-test estimates used by the counting proof.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {k q : ℕ}

namespace FacePartition

/-- Repeating one witness represents the same set with any positive
number of tests, including in the nullary case. -/
theorem FaceTest.of_one {e : Face k I} {B : Finset (LocalVertices V e.val)}
    (h : FaceTest 1 e B) (hq : 0 < q) : FaceTest q e B := by
  obtain ⟨S, hS⟩ := h
  refine ⟨fun X (_j : Fin q) => S X 0, ?_⟩
  rw [← hS]
  ext a
  simp only [mem_witnessUnion]
  constructor
  · rintro ⟨_, ha⟩
    exact ⟨0, ha⟩
  · rintro ⟨j, ha⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact ⟨⟨0, hq⟩, ha⟩

theorem regularOn_faceTest_one {e : Face k I}
    {E Ω : Finset (LocalVertices V e.val)} {d δ : ℝ}
    (h : RegularOn E Ω (FaceTest q e) d δ) (hq : 0 < q) :
    RegularOn E Ω (FaceTest 1 e) d δ :=
  h.mono_tests fun _ hB => hB.of_one hq

theorem discrepancyOn_faceTest_one {e : Face k I}
    {E Ω : Finset (LocalVertices V e.val)} {d δ : ℝ}
    (h : DiscrepancyOn E Ω (FaceTest q e) d δ) (hq : 0 < q) :
    DiscrepancyOn E Ω (FaceTest 1 e) d δ :=
  fun B hB hBΩ => h B (hB.of_one hq) hBΩ

end FacePartition

namespace PartiteComplex

open scoped BigOperators

variable [Fintype I]

/-- Every face may have its own positive test count, including a count
selected from the final face-partition parameters. -/
theorem card_globalDomain_approx_product_of_test_counts
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (q : Finset I → ℕ) (d δ : Finset I → ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hq : ∀ X ∈ H, 0 < q X)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hreg : ∀ X ∈ H, RegularOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest (q X) (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X)) :
    |((LocalVertices.globalDomain R H).card : ℝ) -
      (∏ X ∈ H, d X) * (Fintype.card (∀ i, V i) : ℝ)| ≤
      (∑ X ∈ H, δ X) * (Fintype.card (∀ i, V i) : ℝ) :=
  card_globalDomain_approx_product_full R H d δ hpos hclosed hd hδ
    (fun X hX => FacePartition.regularOn_faceTest_one
      (e := (⟨X, rfl⟩ : Face X.card I)) (q := q X) (hreg X hX) (hq X hX))

/-- Full vertex classes give exact singleton discrepancies. On every
higher face, ordinary lower-subgraph clique-union regularity suffices. -/
theorem card_globalDomain_approx_product_of_clique_regularity
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (hcoherent : ∀ X, R X ⊆ lowerDomain R X)
    (H : Finset (Finset I)) (q : Finset I → ℕ) (d δ : Finset I → ℝ)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hvertices : ∀ X ∈ H, X.card = 1 → R X = Finset.univ)
    (hdvertices : ∀ X ∈ H, X.card = 1 → d X = 1)
    (hq : ∀ X ∈ H, 2 ≤ X.card → 0 < q X)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hreg : ∀ X ∈ H, 2 ≤ X.card →
      RegularOn (R X) (lowerDomain R X)
        (LocalVertices.IsCliqueUnion
          (fun Z : Face (X.card - 1) I => R Z.val) X (q X)) (d X) (δ X)) :
    |((LocalVertices.globalDomain R H).card : ℝ) -
      (∏ X ∈ H, d X) * (Fintype.card (∀ i, V i) : ℝ)| ≤
      (∑ X ∈ H, δ X) * (Fintype.card (∀ i, V i) : ℝ) := by
  apply card_globalDomain_approx_product_full_of_discrepancy R H d δ
    hpos hclosed hd hδ
  intro X hX
  by_cases hcard : X.card = 1
  · intro B _ _ 
    rw [hvertices X hX hcard, hdvertices X hX hcard]
    simp only [discrepancy, Finset.univ_inter, one_mul, sub_self, abs_zero]
    exact mul_nonneg (hδ X hX) (Nat.cast_nonneg _)
  · have htwo : 2 ≤ X.card := by have := hpos X hX; omega
    have ht := (regularOn_lowerDomain_iff_cliqueUnion (q := q X) R hcoherent
      htwo (⟨X, rfl⟩ : Face X.card I) (R X) (d X) (δ X)).mpr (hreg X hX htwo)
    exact (FacePartition.regularOn_faceTest_one
      (e := (⟨X, rfl⟩ : Face X.card I)) (q := q X) ht (hq X hX htwo)).discrepancyOn
      (hd X hX) (hδ X hX)

end PartiteComplex
end SingletonTransfer.Regularity
