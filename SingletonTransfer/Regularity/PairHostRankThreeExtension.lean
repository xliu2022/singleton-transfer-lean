module

public import SingletonTransfer.Regularity.PairHostSourceProgress
public import SingletonTransfer.Regularity.HostRankThreeSourceSuccess
public import SingletonTransfer.Regularity.RankThreeColourApproximation
public import SingletonTransfer.Regularity.RankTwoFutureAlphabet
public import SingletonTransfer.Regularity.RankExtensionRecovery

/-!
# Completing an actual successful pair geometry to rank three

The successful source is split on its actual pair boundaries. The same
geometry carries a full regular, exactly equitable, balanced rank-three
hierarchy and a total original-host decoded source. The source tolerance
and terminal class-order cutoff are numerical choices, so an adaptive
geometric stopping construction can request them before any actual host.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open ComplexPartition VertexRefinement FacePartition PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

namespace ComplexPartition

/-- Independent requested errors on the existing pair rank and new triple rank. -/
def rankThreeError (η γ : ℝ) (j : ℕ) : ℝ := if j = 3 then γ else η

@[simp] theorem rankThreeError_two (η γ : ℝ) : rankThreeError η γ 2 = η := by
  simp only [rankThreeError, show ¬ (2 : ℕ) = 3 by decide, ↓reduceIte]

@[simp] theorem rankThreeError_three (η γ : ℝ) : rankThreeError η γ 3 = γ := by
  simp only [rankThreeError, ↓reduceIte]

/-- Changing the unused triple alphabet preserves a successful source
on every actual pair boundary and preserves its actual edit count. -/
theorem RankThreeSourceSuccess.prepareRankThree
    {I : Type*} [Fintype I] [LinearOrder I] {V : I → Type u}
    [∀ i, Fintype (V i)] {M₂ c q n : ℕ} {γ ν : ℝ}
    {P : Labeling V 2 (rankTwoAlphabet M₂)}
    {f : ∀ e : Face 3 I, LocalVertices V e.val → Fin c}
    (h : RankThreeSourceSuccess P f q γ ν n) (M₃ : ℕ) :
    RankThreeSourceSuccess (P.prepareRankThree M₃) f q γ ν n := by
  obtain ⟨g, hregular, hedit⟩ := h
  refine ⟨g, ?_, hedit⟩
  intro e p hp j
  obtain ⟨p₀, rfl⟩ :=
    (profileAlphabetEquiv (I := I)
      (rankTwoAlphabet_eq_rankThree_through_two M₂ M₃)).surjective p
  simpa only [Labeling.prepareRankThree, relation_changeAlphabet] using
    hregular e p₀ (by
      simpa only [Labeling.prepareRankThree, relation_changeAlphabet] using hp) j

end ComplexPartition

namespace PairHostGeometry

variable {Host : Type v} [Fintype Host] [DecidableEq Host]

/-- A real full rank-three hierarchy and its decoded total original-host
source. Every property concerns the same retained geometry and hierarchy. -/
def RankThreeApproximation (S : PairHostGeometry.{u, v} Host) {c : ℕ}
    (H : Finset Host → Fin c) (M₃ q : ℕ) (η γ σ ν : ℝ) : Prop :=
  ∃ (R : Labeling S.Vertex 3 (rankThreeAlphabet S.alphabet M₃))
    (decode : ∀ e : Face 3 S.Index,
      Profile e.val 2 (rankThreeAlphabet S.alphabet M₃) →
        Fin ((rankThreeAlphabet S.alphabet M₃) 3) → Fin c)
    (H' : Finset Host → Fin c),
    R.truncate (by decide : 2 ≤ 3) = S.hierarchy.prepareRankThree M₃ ∧
    RegularCells R (fun _ => q) (rankThreeError η γ) ∧
    EquitableCells R ∧ ApproxEquitableCells R (rankThreeError η γ) ∧
    BalancedProfiles R σ ∧
    (∀ p : Profile S.Index 3 (rankThreeAlphabet S.alphabet M₃),
      (fiber R p).Nonempty) ∧
    (∀ (e : Face 3 S.Index) (x : LocalVertices S.Vertex e.val),
      H' ((LocalVertices.toEdge x).image S.embedding) =
        decode e (ofAssignment ((S.hierarchy.prepareRankThree M₃).restrict e.val) x)
          (R.topLabel e x)) ∧
    (∀ E, (¬ ∃ x : Σ e : Face 3 S.Index, LocalVertices S.Vertex e.val,
      embeddedAssignmentEdge S.embedding x = E) → H' E = H E) ∧
    (∑ E ∈ changedLabels H H', hostEdgeWeight 3 E) ≤ ν

private theorem rankThreeExtension_edit_triangle {X C : Type*}
    [Fintype X] [DecidableEq X] (f g h : X → C) :
    ((changedLabels f h).card : ℝ) ≤
      (changedLabels f g).card + (changedLabels g h).card := by
  have hsub : changedLabels f h ⊆ changedLabels f g ∪ changedLabels g h := by
    intro x hx
    by_cases hfg : f x = g x
    · exact Finset.mem_union_right _ ((mem_changedLabels g h x).mpr
        (by simpa only [hfg] using (mem_changedLabels f h x).mp hx))
    · exact Finset.mem_union_left _ ((mem_changedLabels f g x).mpr hfg)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- A numerical source tolerance and cutoff suffice to extend any actual
successful pair geometry, with no further existence assumption. The exact
index count permits the balance budget to be selected before the actual
finite index type. The decoded original-host edit cost is nu + 2c/M₃. -/
theorem exists_rankThree_completion_bound
    (c M₂ M₃ q t : ℕ) (hc : 0 < c) (hM₂ : 0 < M₂)
    (hM₃ : 0 < M₃) (hq : 0 < q)
    {η γ β σ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ) (hβ : β < 1) (hσ : σ < 1)
    (hbudget : β + (t.choose 3 : ℝ) * γ *
      Nat.card (Profile (Fin t) 3 (rankThreeAlphabet M₂ M₃)) ≤ σ) :
    ∃ δsrc : ℝ, 0 < δsrc ∧ ∃ K : ℕ, 0 < K ∧
      ∀ (Host : Type v) [Fintype Host] [DecidableEq Host]
        (S : PairHostGeometry.{u, v} Host),
        S.alphabet = M₂ → Fintype.card S.Index = t → K ≤ S.order →
        S.Good q η β → ∀ (H : Finset Host → Fin c) {ν : ℝ}, 0 ≤ ν →
        S.SourceSuccess H q δsrc ν →
        S.RankThreeApproximation H M₃ q η γ σ (ν + 2 * c / M₃) := by
  obtain ⟨δsrc, hδsrc, hsource⟩ :=
    exists_rankThree_colour_approximation_before_index_tests.{0, u} c M₃ hc hM₃ hγ
  obtain ⟨K, hK, hcomplete⟩ := hsource
    (rankThreeAlphabet M₂ M₃) (rankThreeError η γ)
    (rankThreeAlphabet_one _ _) (by simpa only [rankThreeAlphabet_two] using hM₂)
    (rankThreeAlphabet_three _ _) (by simpa only [rankThreeError_two] using hη)
    (rankThreeError_three _ _) q t hq β hβ
  refine ⟨δsrc, hδsrc, K, hK, ?_⟩
  intro Host instCompletionHost instCompletionHostDecEq S halphabet hindex horder hgood H ν hν hs
  subst M₂
  let instCompletionVertexNonempty : ∀ i, Nonempty (S.Vertex i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [S.class_card i]; exact S.order_pos)
  let P := S.hierarchy.prepareRankThree M₃
  have hPregular : RegularCells P (fun _ => q) (rankThreeError η γ) := by
    have hreg := hgood.1.prepareRankThree M₃
    intro p X hX hXs hΩ
    have hcard : X.card = 2 := by omega
    simpa only [hcard, rankThreeError_two] using hreg p X hX hXs hΩ
  have hPbalance : BalancedProfiles P β := hgood.2.2.2.1.prepareRankThree M₃
  have hPequitable : EquitableCells P := hgood.2.1.prepareRankThree M₃
  have hprofile : Fintype.card (Profile S.Index 3 (rankThreeAlphabet S.alphabet M₃)) =
      Nat.card (Profile (Fin t) 3 (rankThreeAlphabet S.alphabet M₃)) := by
    have hi := card_profile S.Index 3 (rankThreeAlphabet S.alphabet M₃)
    have ht : Nat.card (Profile (Fin t) 3 (rankThreeAlphabet S.alphabet M₃)) =
        ∏ j ∈ Finset.Icc 1 3, rankThreeAlphabet S.alphabet M₃ j ^ t.choose j := by
      simpa only [Fintype.card_eq_nat_card, Nat.card_fin] using
        card_profile (Fin t) 3 (rankThreeAlphabet S.alphabet M₃)
    rw [hindex] at hi
    exact hi.trans ht.symm
  have hbudget' : β +
      ((Fintype.card S.Index).choose 3 : ℝ) * rankThreeError η γ 3 *
        Fintype.card (Profile S.Index 3 (rankThreeAlphabet S.alphabet M₃)) ≤ σ := by
    simpa only [hindex, hprofile, rankThreeError_three] using hbudget
  obtain ⟨g, hg, hedit⟩ := hs.prepareRankThree M₃
  obtain ⟨R, decode, htrunc, hreg, happ, hbalance, hsize, _hlocal, hglobal⟩ :=
    hcomplete S.Index hindex.le S.order horder S.Vertex S.class_card σ hbudget'
      P hPregular hPbalance g hg
  let f' : ∀ e : Face 3 S.Index, LocalVertices S.Vertex e.val → Fin c :=
    fun e x => decode e (ofAssignment (P.restrict e.val) x) (R.topLabel e x)
  have hsecond (e : Face 3 S.Index) :
      ((changedLabels (g e) (f' e)).card : ℝ) ≤
        (2 * c / M₃ : ℝ) * (S.order : ℝ) ^ 3 := by
    have hcard : Fintype.card (LocalVertices S.Vertex e.val) = S.order ^ 3 := by
      simpa only [e.property] using LocalVertices.card_eq_pow S.class_card e.val
    simpa only [f', rankThreeAlphabet_three, hcard, Nat.cast_pow] using hglobal e
  have htotal : (∑ e, ((changedLabels (S.tripleSource H e) (f' e)).card : ℝ)) ≤
      (ν + 2 * c / M₃) * Fintype.card (Face 3 S.Index) * (S.order : ℝ) ^ 3 := by
    calc
      _ ≤ ∑ e : Face 3 S.Index,
          (((changedLabels (S.tripleSource H e) (g e)).card : ℝ) +
            (changedLabels (g e) (f' e)).card) :=
        Finset.sum_le_sum (fun e _ => rankThreeExtension_edit_triangle _ _ _)
      _ = (∑ e, ((changedLabels (S.tripleSource H e) (g e)).card : ℝ)) +
          ∑ e, ((changedLabels (g e) (f' e)).card : ℝ) := Finset.sum_add_distrib
      _ ≤ ν * Fintype.card (Face 3 S.Index) * (S.order : ℝ) ^ 3 +
          ∑ _e : Face 3 S.Index, (2 * c / M₃ : ℝ) * (S.order : ℝ) ^ 3 :=
        add_le_add hedit (Finset.sum_le_sum (fun e _ => hsecond e))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hfull : ∀ p : Profile S.Index 3 (rankThreeAlphabet S.alphabet M₃),
      (fiber R p).Nonempty := hbalance.fiber_nonempty hσ
  have hexact : EquitableCells R := by
    apply EquitableCells.of_truncate_and_top_sizes (r := 2) R
    · simpa only [htrunc] using hPequitable
    · intro p e j
      simpa only [htrunc] using hsize e p j
  refine ⟨R, decode, liftFaceSource H S.embedding f', htrunc, hreg, hexact,
    happ, hbalance, hfull, ?_, ?_, ?_⟩
  · intro e x
    exact liftFaceSource_apply H S.embedding f' e x
  · intro E hE
    exact liftFaceSource_eq_of_no_assignment H S.embedding f' E hE
  · exact sum_hostEdgeWeight_liftFaceSource_le_of_total_budget S.embedding H f'
      S.class_card (add_nonneg hν (by positivity)) htotal

end PairHostGeometry

end SingletonTransfer.Regularity
