module

public import SingletonTransfer.Regularity.ComplexCliqueDomains
public import SingletonTransfer.Regularity.PolyadClique

/-!
# Actual clique-union regularity on coherent lower complexes

A face-union test contained in an actual lower clique domain can be
trimmed face by face to that lower relation system without changing the
test. Thus the face tests in the complex counting proof agree with the
usual lower-subgraph clique-union tests at identical parameters.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v

attribute [local instance] Classical.propDecidable

variable {k q : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- Tests contained in an arbitrary lower clique domain can be trimmed
to its actual lower faces, keeping the number of tests unchanged. -/
theorem faceTest_iff_cliqueUnion_of_subset (hk : 0 < k)
    (S : ∀ X : Face (k - 1) I, Finset (LocalVertices V X.val))
    (e : Face k I) (B : Finset (LocalVertices V e.val))
    (hB : B ⊆ LocalVertices.cliqueDomain S e.val) :
    FacePartition.FaceTest q e B ↔ LocalVertices.IsCliqueUnion S e.val q B := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨fun j X => T X j ∩ S X, fun _ _ => Finset.inter_subset_right, ?_⟩
    rw [LocalVertices.cliqueUnion_inter,
      ← FacePartition.witnessUnion_eq_cliqueUnion hk T e, hT]
    exact Finset.inter_eq_left.mpr hB
  · exact FacePartition.faceTest_of_isCliqueUnion hk

/-- Face-test and lower-subgraph regularity are exactly equivalent on
the same actual clique domain, even when that domain is empty. -/
theorem regularOn_faceTest_iff_cliqueUnion (hk : 0 < k)
    (S : ∀ X : Face (k - 1) I, Finset (LocalVertices V X.val))
    (e : Face k I) (E : Finset (LocalVertices V e.val)) (d δ : ℝ) :
    RegularOn E (LocalVertices.cliqueDomain S e.val) (FacePartition.FaceTest q e) d δ ↔
      RegularOn E (LocalVertices.cliqueDomain S e.val)
        (LocalVertices.IsCliqueUnion S e.val q) d δ := by
  constructor
  · intro h B hB hBΩ hlarge
    exact h B ((faceTest_iff_cliqueUnion_of_subset hk S e B hBΩ).mpr hB) hBΩ hlarge
  · intro h B hB hBΩ hlarge
    exact h B ((faceTest_iff_cliqueUnion_of_subset hk S e B hBΩ).mp hB) hBΩ hlarge

namespace PartiteComplex

/-- The regularity condition used by complex counting is the usual
actual clique-union condition on every coherent lower domain. -/
theorem regularOn_lowerDomain_iff_cliqueUnion
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (hcoherent : ∀ Y, R Y ⊆ lowerDomain R Y)
    (hk : 2 ≤ k) (e : Face k I) (E : Finset (LocalVertices V e.val)) (d δ : ℝ) :
    RegularOn E (lowerDomain R e.val) (FacePartition.FaceTest q e) d δ ↔
      RegularOn E (lowerDomain R e.val)
        (LocalVertices.IsCliqueUnion (fun Z : Face (k - 1) I => R Z.val) e.val q) d δ := by
  rcases e with ⟨X, hX⟩
  subst k
  rw [lowerDomain_eq_cliqueDomain R hcoherent X hk]
  exact regularOn_faceTest_iff_cliqueUnion (by omega) _ ⟨X, rfl⟩ E d δ

end PartiteComplex

variable [Fintype I]

/-- On a supported lower graph, face-test regularity of the actual host
relation is exactly full unordered hypergraph clique-union regularity. -/
theorem host_faceTest_regularity_iff_cliqueRegular (hk : 3 ≤ k)
    (S : ∀ X : Face (k - 1) I, Finset (LocalVertices V X.val))
    (e : Face k I) (G : KGraph k (Sigma V)) (q : ℕ) (d δ : ℝ) :
    RegularOn (LocalVertices.hostRelation G e.val) (LocalVertices.cliqueDomain S e.val)
      (FacePartition.FaceTest q e) d δ ↔
      G.CliqueRegular (partiteGraph (restrictRelations S e.val)) q d δ := by
  rcases e with ⟨X, hX⟩
  subst k
  have hlocal :
      RegularOn (LocalVertices.hostRelation G X) (LocalVertices.cliqueDomain S X)
        (FacePartition.FaceTest q (⟨X, rfl⟩ : Face X.card I)) d δ ↔
      RegularOn (LocalVertices.hostEdges G (LocalVertices.cliqueDomain S X))
        (LocalVertices.cliqueDomain S X) (LocalVertices.IsCliqueUnion S X q) d δ := by
    refine (regularOn_faceTest_iff_cliqueUnion (q := q) (by omega) S ⟨X, rfl⟩
      (LocalVertices.hostRelation G X) d δ).trans ?_
    constructor
    · intro h B hB hBΩ hlarge
      have ht := h B hB hBΩ hlarge
      rw [LocalVertices.relativeDensity_hostRelation] at ht
      rw [LocalVertices.relativeDensity_hostEdges_subset G hBΩ]
      exact ht
    · intro h B hB hBΩ hlarge
      have ht := h B hB hBΩ hlarge
      rw [LocalVertices.relativeDensity_hostEdges_subset G hBΩ] at ht
      rw [LocalVertices.relativeDensity_hostRelation]
      exact ht
  exact hlocal.trans (partite_regularity_iff_restricted_cliqueRegular S X
    (by omega) (by omega) G q d δ)

namespace PartiteComplex

/-- A coherent lower complex uses the actual supported lower graph in
the standard hypergraph regularity condition, with no parameter change. -/
theorem host_lowerDomain_regularity_iff_cliqueRegular
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (hcoherent : ∀ Y, R Y ⊆ lowerDomain R Y)
    (hk : 3 ≤ k) (e : Face k I) (G : KGraph k (Sigma V)) (q : ℕ) (d δ : ℝ) :
    RegularOn (LocalVertices.hostRelation G e.val) (lowerDomain R e.val)
      (FacePartition.FaceTest q e) d δ ↔
      G.CliqueRegular (partiteGraph (restrictRelations
        (fun Z : Face (k - 1) I => R Z.val) e.val)) q d δ := by
  rcases e with ⟨X, hX⟩
  subst k
  rw [lowerDomain_eq_cliqueDomain R hcoherent X (by omega)]
  exact host_faceTest_regularity_iff_cliqueRegular hk _ ⟨X, rfl⟩ G q d δ

end PartiteComplex
end SingletonTransfer.Regularity
