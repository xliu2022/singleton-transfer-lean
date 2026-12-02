module

public import SingletonTransfer.Regularity.UnionDiscrepancy
public import SingletonTransfer.Regularity.FiberFaceTests

/-!
# From one clique test to a prescribed number of clique tests

Actual face tests, local lower-relation clique tests and unordered
hypergraph clique tests are finite unions of their one-test versions.
Their one-test families are closed under intersections. The finite-union
discrepancy bound therefore gives the conversion at the same density.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

universe u v

namespace KGraph

open Regularity

variable {k r q : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- One actual clique test is the clique set of one actual lower subgraph. -/
theorem isCliqueUnion_one_iff (L : KGraph r V) (k : ℕ)
    (B : Finset (Finset V)) :
    L.IsCliqueUnion k 1 B ↔
      ∃ J : KGraph r V, J.edges ⊆ L.edges ∧ (J.cliqueGraph k).edges = B := by
  constructor
  · rintro ⟨Q, hQ, hB⟩
    exact ⟨Q 0, hQ 0, (cliqueUnion_one Q k).symm.trans hB⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨fun _ => J, fun _ => hJ, cliqueUnion_one _ _⟩

/-- Intersecting two actual single-subgraph tests gives another such test. -/
theorem isCliqueUnion_one_inter {L : KGraph r V} {A B : Finset (Finset V)}
    (hA : L.IsCliqueUnion k 1 A) (hB : L.IsCliqueUnion k 1 B) :
    L.IsCliqueUnion k 1 (A ∩ B) := by
  obtain ⟨J, hJ, rfl⟩ := (isCliqueUnion_one_iff L k A).mp hA
  obtain ⟨J', hJ', rfl⟩ := (isCliqueUnion_one_iff L k B).mp hB
  let M : KGraph r V :=
    { edges := J.edges ∩ J'.edges
      uniform := fun e he => J.uniform e (Finset.mem_inter.mp he).1 }
  apply (isCliqueUnion_one_iff L k _).mpr
  refine ⟨M, fun _ he => hJ (Finset.mem_inter.mp he).1, ?_⟩
  ext e
  simp only [Finset.mem_inter, mem_cliqueGraph]
  constructor
  · rintro ⟨hcard, hclique⟩
    exact ⟨⟨hcard, fun s hs hsr => (Finset.mem_inter.mp (hclique s hs hsr)).1⟩,
      ⟨hcard, fun s hs hsr => (Finset.mem_inter.mp (hclique s hs hsr)).2⟩⟩
  · rintro ⟨⟨hcard, hclique⟩, ⟨_, hclique'⟩⟩
    exact ⟨hcard, fun s hs hsr => Finset.mem_inter.mpr
      ⟨hclique s hs hsr, hclique' s hs hsr⟩⟩

/-- The full clique-union test family consists of actual unions of one-tests. -/
theorem isCliqueUnion_iff_testUnion (L : KGraph r V) (k q : ℕ)
    (B : Finset (Finset V)) :
    L.IsCliqueUnion k q B ↔ IsTestUnion (L.IsCliqueUnion k 1) q B := by
  constructor
  · rintro ⟨Q, hQ, hB⟩
    exact ⟨fun j => ((Q j).cliqueGraph k).edges,
      fun j => (isCliqueUnion_one_iff L k _).mpr ⟨Q j, hQ j, rfl⟩, hB⟩
  · rintro ⟨A, hA, hB⟩
    have hex : ∀ j, ∃ J : KGraph r V,
        J.edges ⊆ L.edges ∧ (J.cliqueGraph k).edges = A j :=
      fun j => (isCliqueUnion_one_iff L k (A j)).mp (hA j)
    choose Q hQ hQA using hex
    refine ⟨Q, hQ, ?_⟩
    simpa only [cliqueUnion, hQA] using hB

/-- Every union of `q` actual lower-subgraph clique sets has discrepancy
at most `2^q` times the one-test budget. -/
theorem CliqueDiscrepancy.of_one {G : KGraph k V} {L : KGraph r V}
    {d ε : ℝ} (h : G.CliqueDiscrepancy L 1 d ε) (q : ℕ) (hε : 0 ≤ ε) :
    G.CliqueDiscrepancy L q d ((2 : ℝ) ^ q * ε) := by
  intro B hB hBΩ
  exact (DiscrepancyOn.testUnion_pow h
    (fun _ _ hA hB => isCliqueUnion_one_inter hA hB) q hε)
    B ((isCliqueUnion_iff_testUnion L k q B).mp hB) hBΩ

/-- One-subgraph discrepancy implies the requested clique regularity
when the expanded error fits below the square of its tolerance. -/
theorem CliqueDiscrepancy.regularOn_of_one {G : KGraph k V} {L : KGraph r V}
    {d ε δ : ℝ} (h : G.CliqueDiscrepancy L 1 d ε) (q : ℕ) (hε : 0 ≤ ε)
    (hL : (L.cliqueGraph k).edges.Nonempty) (hδ : 0 < δ)
    (hbudget : (2 : ℝ) ^ q * ε ≤ δ ^ 2) : G.CliqueRegular L q d δ := by
  have hsquare : G.CliqueDiscrepancy L q d (δ ^ 2) := by
    intro B hB hBΩ
    exact (h.of_one q hε B hB hBΩ).trans
      (mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _))
  exact hsquare.regularOn hL hδ

/-- The one-subgraph regularity conversion includes the small-test
discrepancy bound, using only `0 ≤ d ≤ 1`. -/
theorem CliqueRegular.of_one {G : KGraph k V} {L : KGraph r V}
    {d ε δ : ℝ} (h : G.CliqueRegular L 1 d ε) (q : ℕ)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε)
    (hL : (L.cliqueGraph k).edges.Nonempty) (hδ : 0 < δ)
    (hbudget : (2 : ℝ) ^ q * ε ≤ δ ^ 2) : G.CliqueRegular L q d δ :=
  (h.discrepancyOn hd hε).regularOn_of_one q hε hL hδ hbudget

end KGraph

namespace Regularity

attribute [local instance] Classical.propDecidable

namespace FacePartition

variable {k q : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- A face test is exactly an actual union of the specified number of one-tests. -/
theorem faceTest_iff_testUnion (hk : 0 < k) (e : Face k I)
    (B : Finset (LocalVertices V e.val)) :
    FaceTest q e B ↔ IsTestUnion (FaceTest (V := V) 1 e) q B := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨fun j => LocalVertices.cliqueDomain (fun X => S X j) e.val,
      fun j => (faceTest_one_iff_cliqueDomain hk e _).mpr
        ⟨fun X => S X j, rfl⟩, ?_⟩
    rw [witnessUnion_eq_cliqueUnion hk] at hS
    exact hS
  · rintro ⟨A, hA, hB⟩
    have hex : ∀ j, ∃ S : ∀ X : Face (k - 1) I, Finset (LocalVertices V X.val),
        LocalVertices.cliqueDomain S e.val = A j :=
      fun j => (faceTest_one_iff_cliqueDomain hk e _).mp (hA j)
    choose S hS using hex
    refine ⟨fun X j => S j X, ?_⟩
    rw [witnessUnion_eq_cliqueUnion hk]
    simpa only [LocalVertices.cliqueUnion, hS] using hB

theorem discrepancyOn_faceTest_of_one (hk : 0 < k) (e : Face k I)
    {E Ω : Finset (LocalVertices V e.val)} {d ε : ℝ}
    (h : DiscrepancyOn E Ω (FaceTest 1 e) d ε) (q : ℕ) (hε : 0 ≤ ε) :
    DiscrepancyOn E Ω (FaceTest q e) d ((2 : ℝ) ^ q * ε) := by
  intro B hB hBΩ
  exact (h.testUnion_pow (fun _ _ hA hB => faceTest_one_inter hk e hA hB) q hε)
    B ((faceTest_iff_testUnion hk e B).mp hB) hBΩ

theorem regularOn_faceTest_of_one_discrepancy (hk : 0 < k) (e : Face k I)
    {E Ω : Finset (LocalVertices V e.val)} {d ε δ : ℝ}
    (h : DiscrepancyOn E Ω (FaceTest 1 e) d ε) (q : ℕ)
    (hε : 0 ≤ ε) (hΩ : Ω.Nonempty) (hδ : 0 < δ)
    (hbudget : (2 : ℝ) ^ q * ε ≤ δ ^ 2) : RegularOn E Ω (FaceTest q e) d δ := by
  have hu := h.regularOn_testUnion
    (fun _ _ hA hB => faceTest_one_inter hk e hA hB) q hε hΩ hδ hbudget
  exact hu.mono_tests fun B hB => (faceTest_iff_testUnion hk e B).mp hB

theorem regularOn_faceTest_of_one (hk : 0 < k) (e : Face k I)
    {E Ω : Finset (LocalVertices V e.val)} {d ε δ : ℝ}
    (h : RegularOn E Ω (FaceTest 1 e) d ε) (q : ℕ)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε)
    (hΩ : Ω.Nonempty) (hδ : 0 < δ) (hbudget : (2 : ℝ) ^ q * ε ≤ δ ^ 2) :
    RegularOn E Ω (FaceTest q e) d δ :=
  regularOn_faceTest_of_one_discrepancy hk e (h.discrepancyOn hd hε)
    q hε hΩ hδ hbudget

end FacePartition

namespace LocalVertices

variable {r q : ℕ} {I : Type u} {V : I → Type v} [∀ i, Fintype (V i)]

@[simp] theorem cliqueUnion_one
    (Q : Fin 1 → ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I) :
    cliqueUnion Q Y = cliqueDomain (Q 0) Y := by
  ext a
  rw [mem_cliqueUnion]
  exact ⟨fun ⟨j, hj⟩ => by simpa only [Fin.eq_zero j] using hj,
    fun ha => ⟨0, ha⟩⟩

theorem isCliqueUnion_one_iff
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val))
    (Y : Finset I) (B : Finset (LocalVertices V Y)) :
    IsCliqueUnion S Y 1 B ↔
      ∃ Q : ∀ X : Face r I, Finset (LocalVertices V X.val),
        (∀ X, Q X ⊆ S X) ∧ cliqueDomain Q Y = B := by
  constructor
  · rintro ⟨Q, hQ, hB⟩
    exact ⟨Q 0, hQ 0, (cliqueUnion_one Q Y).symm.trans hB⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨fun _ => Q, fun _ => hQ, cliqueUnion_one _ _⟩

theorem isCliqueUnion_one_inter
    {S : ∀ X : Face r I, Finset (LocalVertices V X.val)}
    {Y : Finset I} {A B : Finset (LocalVertices V Y)}
    (hA : IsCliqueUnion S Y 1 A) (hB : IsCliqueUnion S Y 1 B) :
    IsCliqueUnion S Y 1 (A ∩ B) := by
  obtain ⟨Q, hQ, rfl⟩ := (isCliqueUnion_one_iff S Y A).mp hA
  obtain ⟨Q', _, rfl⟩ := (isCliqueUnion_one_iff S Y B).mp hB
  exact (isCliqueUnion_one_iff S Y _).mpr
    ⟨fun X => Q X ∩ Q' X, fun X => Finset.inter_subset_left.trans (hQ X),
      cliqueDomain_inter Q Q' Y⟩

theorem isCliqueUnion_iff_testUnion
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val))
    (Y : Finset I) (q : ℕ) (B : Finset (LocalVertices V Y)) :
    IsCliqueUnion S Y q B ↔ IsTestUnion (IsCliqueUnion S Y 1) q B := by
  constructor
  · rintro ⟨Q, hQ, hB⟩
    exact ⟨fun j => cliqueDomain (Q j) Y,
      fun j => (isCliqueUnion_one_iff S Y _).mpr ⟨Q j, hQ j, rfl⟩, hB⟩
  · rintro ⟨A, hA, hB⟩
    have hex : ∀ j, ∃ Q : ∀ X : Face r I, Finset (LocalVertices V X.val),
        (∀ X, Q X ⊆ S X) ∧ cliqueDomain Q Y = A j :=
      fun j => (isCliqueUnion_one_iff S Y (A j)).mp (hA j)
    choose Q hQ hQA using hex
    refine ⟨Q, hQ, ?_⟩
    simpa only [cliqueUnion, hQA] using hB

theorem discrepancyOn_cliqueUnion_of_one
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I)
    {E Ω : Finset (LocalVertices V Y)} {d ε : ℝ}
    (h : DiscrepancyOn E Ω (IsCliqueUnion S Y 1) d ε) (q : ℕ) (hε : 0 ≤ ε) :
    DiscrepancyOn E Ω (IsCliqueUnion S Y q) d ((2 : ℝ) ^ q * ε) := by
  intro B hB hBΩ
  exact (h.testUnion_pow (fun _ _ hA hB => isCliqueUnion_one_inter hA hB) q hε)
    B ((isCliqueUnion_iff_testUnion S Y q B).mp hB) hBΩ

theorem regularOn_cliqueUnion_of_one_discrepancy
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I)
    {E Ω : Finset (LocalVertices V Y)} {d ε δ : ℝ}
    (h : DiscrepancyOn E Ω (IsCliqueUnion S Y 1) d ε) (q : ℕ)
    (hε : 0 ≤ ε) (hΩ : Ω.Nonempty) (hδ : 0 < δ)
    (hbudget : (2 : ℝ) ^ q * ε ≤ δ ^ 2) :
    RegularOn E Ω (IsCliqueUnion S Y q) d δ := by
  have hu := h.regularOn_testUnion
    (fun _ _ hA hB => isCliqueUnion_one_inter hA hB) q hε hΩ hδ hbudget
  exact hu.mono_tests fun B hB => (isCliqueUnion_iff_testUnion S Y q B).mp hB

theorem regularOn_cliqueUnion_of_one
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I)
    {E Ω : Finset (LocalVertices V Y)} {d ε δ : ℝ}
    (h : RegularOn E Ω (IsCliqueUnion S Y 1) d ε) (q : ℕ)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε)
    (hΩ : Ω.Nonempty) (hδ : 0 < δ) (hbudget : (2 : ℝ) ^ q * ε ≤ δ ^ 2) :
    RegularOn E Ω (IsCliqueUnion S Y q) d δ :=
  regularOn_cliqueUnion_of_one_discrepancy S Y (h.discrepancyOn hd hε)
    q hε hΩ hδ hbudget

end LocalVertices
end Regularity
end SingletonTransfer
