module

public import SingletonTransfer.Regularity.RankThreeReducedEmbedding
public import SingletonTransfer.Regularity.CommonFaceTestCounts
public import SingletonTransfer.Regularity.LowerErrorBudget
public import SingletonTransfer.Regularity.HierarchyBudgets

/-!
# A common actual reduced-embedding scale for a finite forbidden family

The top error is minimized before the pair alphabet is chosen. At each
later pair alphabet, one lower error, one face-test count and one cluster
cutoff suffice simultaneously for the entire finite forbidden family.
Stronger actual regularity maps each reduced embedding into the constituent
system required for its source graph, and hence into the original host.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition ComplexPartition

universe u v w z

attribute [local instance] Classical.propDecidable

namespace FacePartition

variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] (P : FacePartition k I V)

/-- Increasing the error and reducing the positive test count can only
add regular dense tuples; the original source and density threshold agree. -/
theorem regularReduced_tuple_mono
    (Ω H : ∀ e : Face k I, Finset (LocalVertices V e.val))
    {q Q : ℕ} {δ ε τ : ℝ} (hq : 0 < q) (hqQ : q ≤ Q) (hδε : δ ≤ ε)
    (e : Face k I) (p : P.Profile e)
    (hp : p ∈ (P.regularReduced Ω H (fun X _ => FaceTest Q X) δ τ).tuples e) :
    p ∈ (P.regularReduced Ω H (fun X _ => FaceTest q X) ε τ).tuples e := by
  have h := (P.mem_denseProfiles e (Ω e) (H e)
    (P.PolyadRegular e (Ω e) (H e) (fun _ => FaceTest Q e) δ) τ p).mp hp
  apply (P.mem_denseProfiles e (Ω e) (H e)
    (P.PolyadRegular e (Ω e) (H e) (fun _ => FaceTest q e) ε) τ p).mpr
  exact ⟨(regularOn_faceTest_of_le h.1 hq hqQ).mono_error hδε, h.2⟩

/-- A reduced embedding retains its index map and all face labels when
the requested regularity conditions are weakened. -/
def weakenRegularReducedEmbedding {J : Type w} (F : KGraph k J)
    (Ω H : ∀ e : Face k I, Finset (LocalVertices V e.val))
    {q Q : ℕ} {δ ε τ : ℝ} (hq : 0 < q) (hqQ : q ≤ Q) (hδε : δ ≤ ε)
    (g : ReducedGraph.Embedding F
      (P.regularReduced Ω H (fun X _ => FaceTest Q X) δ τ)) :
    ReducedGraph.Embedding F
      (P.regularReduced Ω H (fun X _ => FaceTest q X) ε τ) where
  vertexMap := g.vertexMap
  faceColours := g.faceColours
  map_edge X hX := P.regularReduced_tuple_mono Ω H hq hqQ hδε _ _ (g.map_edge X hX)

end FacePartition

namespace ComplexPartition

variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]

/-- A common positive top tolerance works for the entire finite family
before any pair alphabet is specified. The resulting actual regular
reduced graph is forbidden-free whenever the original host is. -/
theorem exists_top_tolerance_for_rankThree_regularReduced_freeFamily
    (F : ∀ i, KGraph 3 (C i)) {dmin : ℝ} (hdmin : 0 < dmin) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (M : ℕ) (hM : 0 < M),
      ∃ η : ℝ, 0 < η ∧ ∃ Q : ℕ, 0 < Q ∧ ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n →
          ∀ (I : Type w) [Fintype I] [LinearOrder I] (V : I → Type z)
            [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [DecidableEq (Sigma V)],
            (∀ i, Fintype.card (V i) = n) →
            ∀ (a : ℕ → ℕ) (_ha1 : a 1 = 1) (ha2 : a 2 = M)
              (P : Labeling V 2 a)
              (hsurj : ∀ e : Face 2 I, Function.Surjective (P.topLabel e))
              (G : KGraph 3 (Sigma V)),
              RegularCells P (fun _ => 1) (fun _ => η) →
              KGraph.FreeFamily F G →
                ReducedGraph.FreeFamily F
                  ((P.pairFacePartition (ha2.symm ▸ hM) hsurj).regularReduced
                    (fun _ => Finset.univ) (fun X => hostRelation G X.val)
                    (fun X _ => FaceTest Q X) δ dmin) := by
  let : ∀ i, LinearOrder (C i) := fun i =>
    LinearOrder.lift' (Fintype.equivFin (C i)) (Fintype.equivFin (C i)).injective
  choose δ hδ hparameters using fun i =>
    exists_top_tolerance_for_rankThree_regularReduced_embedding (F i) hdmin
  refine ⟨finiteLowerBound δ, finiteLowerBound_pos δ hδ, ?_⟩
  intro M hM
  choose η hη Q hQ N hN hlift using fun i => hparameters i M hM
  let Qall : ℕ := (∑ i, Q i) + 1
  let Nall : ℕ := (∑ i, N i) + 1
  have hQall (i : ι) : Q i ≤ Qall :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_succ _)
  have hNall (i : ι) : N i ≤ Nall :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_succ _)
  refine ⟨finiteLowerBound η, finiteLowerBound_pos η hη,
    Qall, Nat.succ_pos _, Nall, Nat.succ_pos _, ?_⟩
  intro n hn I instI instOrd V instV instNonempty instSigma hsize a ha1 ha2 P hsurj G hreg hfree i hi
  obtain ⟨e⟩ := hi
  let B := P.pairFacePartition (ha2.symm ▸ hM) hsurj
  let e' := B.weakenRegularReducedEmbedding (F i)
    (fun _ => Finset.univ) (fun X => hostRelation G X.val)
    (hQ i) (hQall i) (finiteLowerBound_le δ i) e
  have hreg' : RegularCells P (fun _ => 1) (fun _ => η i) :=
    hreg.mono_error (fun _ _ => finiteLowerBound_le η i)
  obtain ⟨f, _⟩ := hlift i n ((hNall i).trans hn) I V hsize a ha1 ha2 P hsurj G hreg' e'
  exact hfree i ⟨f⟩

end ComplexPartition
end SingletonTransfer.Regularity
