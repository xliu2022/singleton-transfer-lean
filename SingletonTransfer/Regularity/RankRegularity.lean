module

public import SingletonTransfer.Regularity.RankExtension
public import SingletonTransfer.Regularity.EquitableProfileCounts

/-!
# Regularity through rank extension

The new-rank hypotheses are stated using actual face tests. The lower
ranks retain their original relations and regularity, and the existing
clique-test equivalence supplies the hierarchy's `RegularCells` interface.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {r s : ℕ} {a : ℕ → ℕ}

/-- Express the existing hierarchy regularity with the same actual face tests
used to construct a new layer. -/
theorem regularCells_iff_faceTest (P : Labeling V s a)
    (q : Finset I → ℕ) (δ : ℕ → ℝ) :
    RegularCells P q δ ↔
      ∀ p : Profile I s a, ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s →
        (lowerDomain (relation P p) X).Nonempty →
        RegularOn (relation P p X) (lowerDomain (relation P p) X)
          (FacePartition.FaceTest (q X) (⟨X, rfl⟩ : Face X.card I))
          ((a X.card : ℝ)⁻¹) (δ X.card) := by
  constructor <;> intro h p X hX hXs hΩ
  · exact (regularOn_lowerDomain_iff_cliqueUnion (q := q X)
      (relation P p) (relation_coherent P p) hX ⟨X, rfl⟩
      (relation P p X) _ _).mpr (h p X hX hXs hΩ)
  · exact (regularOn_lowerDomain_iff_cliqueUnion (q := q X)
      (relation P p) (relation_coherent P p) hX ⟨X, rfl⟩
      (relation P p X) _ _).mp (h p X hX hXs hΩ)

omit [Fintype I] in
/-- Naming a face by its cardinality or by an equal prescribed rank gives
the same test predicate. -/
theorem faceTest_mk_iff_of_card_eq {k t : ℕ} (X : Finset I) (hX : X.card = k)
    (B : Finset (LocalVertices V X)) :
    FacePartition.FaceTest t (⟨X, rfl⟩ : Face X.card I) B ↔
      FacePartition.FaceTest t (⟨X, hX⟩ : Face k I) B := by
  subst k
  rfl

/-- Discarding higher ranks retains the regularity on all lower cells. -/
theorem RegularCells.truncate {P : Labeling V s a} {q : Finset I → ℕ}
    {δ : ℕ → ℝ} (hP : RegularCells P q δ) (h : r ≤ s)
    (hext : Function.Surjective (fun p : Profile I s a => truncateProfile p h)) :
    RegularCells (P.truncate h) q δ := by
  rw [regularCells_iff_faceTest] at hP ⊢
  intro p X hX hXr hΩ
  obtain ⟨p', rfl⟩ := hext p
  rw [lowerDomain_truncate P p' h X (by omega)] at hΩ
  rw [relation_truncate P p' h X hXr,
    lowerDomain_truncate P p' h X (by omega)]
  exact hP p' X hX (hXr.trans h) hΩ

/-- Lower regularity and actual regular colour fibres on the new boundaries
assemble into regularity of the full extended hierarchy. -/
theorem RegularCells.extend (P : Labeling V r a)
    (L : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1)))
    (q : Finset I → ℕ) (δ : ℕ → ℝ) (hP : RegularCells P q δ)
    (hnew : ∀ p : Profile I r a, ∀ e : Face (r + 1) I, ∀ c : Fin (a (r + 1)),
      (relation P p e.val).Nonempty →
      RegularOn ((relation P p e.val).filter (fun x => L e x = c))
        (relation P p e.val) (FacePartition.FaceTest (q e.val) e)
        ((a (r + 1) : ℝ)⁻¹) (δ (r + 1))) :
    RegularCells (P.extend L) q δ := by
  rw [regularCells_iff_faceTest] at hP ⊢
  intro p X hX hXr hΩ
  let p0 := truncateProfile p (Nat.le_succ r)
  by_cases hlow : X.card ≤ r
  · rw [lowerDomain_extend P L p X hXr] at hΩ
    rw [relation_extend_lower P L p X hlow,
      lowerDomain_extend P L p X hXr]
    exact hP p0 X hX hlow hΩ
  · have hcard : X.card = r + 1 := by omega
    let e : Face (r + 1) I := ⟨X, hcard⟩
    have hΩ' : (relation P p0 e.val).Nonempty := by
      simpa only [p0, ← lowerDomain_extend_top P L p e] using hΩ
    have ht := hnew p0 e (topProfileLabel p e) hΩ'
    rw [← relation_extend_top P L p e,
      ← lowerDomain_extend_top P L p e] at ht
    intro B hB hBΩ hlarge
    have hB' : FacePartition.FaceTest (q e.val) e B :=
      (faceTest_mk_iff_of_card_eq X hcard B).mp hB
    have hlarge' : δ (r + 1) *
        ((lowerDomain (relation (P.extend L) p) e.val).card : ℝ) ≤ B.card := by
      simpa only [e, hcard] using hlarge
    simpa only [e, hcard] using ht B hB' hBΩ hlarge'

omit [LinearOrder I] in
/-- Rank zero and rank one have no higher-cell regularity requirements. -/
theorem RegularCells.of_rank_le_one (P : Labeling V s a)
    (q : Finset I → ℕ) (δ : ℕ → ℝ) (hs : s ≤ 1) : RegularCells P q δ := by
  intro p X hX hXs
  omega

end SingletonTransfer.Regularity.ComplexPartition
