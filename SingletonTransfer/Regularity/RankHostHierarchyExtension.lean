module

public import SingletonTransfer.Regularity.RankHostGeometrySourceAlternative
public import SingletonTransfer.Regularity.SuccessorRankAlphabet
public import SingletonTransfer.Regularity.GeneralRankColourApproximation
public import SingletonTransfer.Regularity.RankExtensionRecovery

/-!
# Completing an actual successful finite-rank host geometry

A real successful source on a rank-(r+1) hierarchy is split on those same
actual boundaries. The resulting complete rank-(r+2) hierarchy is regular,
exactly equitable and balanced, and decodes one total original-host source.
Its numerical source tolerance and order cutoff precede every actual host.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement FacePartition WeightedKernel

universe u v

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {Host : Type v} [Fintype Host] [DecidableEq Host]

/-- One actual full successor hierarchy and its total original-host
decoded source. Every conclusion concerns the same hierarchy and decoder. -/
def RankApproximation (S : RankHostGeometry.{u, v} r Host) {c : ℕ}
    (H : Finset Host → Fin c) (M q : ℕ) (δ : ℕ → ℝ) (σ ν : ℝ) : Prop :=
  ∃ (R : Labeling S.Vertex (r + 2) (successorRankAlphabet r S.alphabet M))
    (decode : ∀ e : Face (r + 2) S.Index,
      Profile e.val (r + 1) (successorRankAlphabet r S.alphabet M) →
        Fin ((successorRankAlphabet r S.alphabet M) (r + 2)) → Fin c)
    (H' : Finset Host → Fin c),
    R.truncate (Nat.le_succ (r + 1)) = S.hierarchy.prepareSuccessor M ∧
    RegularCells R (fun _ => q) δ ∧ EquitableCells R ∧ ApproxEquitableCells R δ ∧
    BalancedProfiles R σ ∧
    (∀ p : Profile S.Index (r + 2) (successorRankAlphabet r S.alphabet M),
      (fiber R p).Nonempty) ∧
    (∀ (e : Face (r + 2) S.Index) (x : LocalVertices S.Vertex e.val),
      H' ((LocalVertices.toEdge x).image S.embedding) =
        decode e (ofAssignment ((S.hierarchy.prepareSuccessor M).restrict e.val) x)
          (R.topLabel e x)) ∧
    (∀ E, (¬ ∃ x : Σ e : Face (r + 2) S.Index, LocalVertices S.Vertex e.val,
      embeddedAssignmentEdge S.embedding x = E) → H' E = H E) ∧
    mass (hostEdgeWeight (r + 2)) (changedLabels H H') ≤ ν

private theorem rankExtension_edit_triangle {X C : Type*} [Fintype X] [DecidableEq X]
    (f g h : X → C) :
    ((changedLabels f h).card : ℝ) ≤
      (changedLabels f g).card + (changedLabels g h).card := by
  have hsub : changedLabels f h ⊆ changedLabels f g ∪ changedLabels g h := by
    intro x hx
    by_cases hfg : f x = g x
    · exact Finset.mem_union_right _ ((mem_changedLabels g h x).mpr
        (by simpa only [hfg] using (mem_changedLabels f h x).mp hx))
    · exact Finset.mem_union_left _ ((mem_changedLabels f g x).mpr hfg)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Numerical source tolerance and class order suffice for the next full
rank. The total original-host source edit cost is nu + 2c/M. -/
theorem exists_rank_completion_bound
    (r c M q t : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hM : 0 < M) (hq : 0 < q)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j)
    {δ : ℕ → ℝ} {β σ : ℝ}
    (hδ : ∀ j ∈ Finset.Icc 2 (r + 1), 0 ≤ δ j) (hnew : 0 < δ (r + 2))
    (hβ : β < 1) (hσ : σ < 1)
    (hbudget : β + (t.choose (r + 2) : ℝ) * δ (r + 2) *
      Nat.card (Profile (Fin t) (r + 2) (successorRankAlphabet r a M)) ≤ σ) :
    ∃ δsrc : ℝ, 0 < δsrc ∧ ∃ K : ℕ, 0 < K ∧
      ∀ (Host : Type v) [Fintype Host] [DecidableEq Host]
        (S : RankHostGeometry.{u, v} r Host),
        S.alphabet = a → Fintype.card S.Index = t → K ≤ S.order →
        S.Good q δ β → ∀ (H : Finset Host → Fin c) {ν : ℝ}, 0 ≤ ν →
        S.SourceSuccess H q δsrc ν → S.RankApproximation H M q δ σ (ν + 2 * c / M) := by
  obtain ⟨δsrc, hδsrc, hsource⟩ :=
    exists_rank_colour_approximation_before_rank_index_tests.{0, u} c M hc hM hnew
  have ha' : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < successorRankAlphabet r a M j := by
    intro j hj
    rw [successorRankAlphabet_old r a M (Finset.mem_Icc.mp hj).2]
    exact ha j hj
  obtain ⟨K, hK, hcomplete⟩ := hsource (r + 1) (by omega)
    (successorRankAlphabet r a M) δ
    (by simpa only [successorRankAlphabet_one] using ha1)
    ha' (successorRankAlphabet_top r a M) hδ rfl q t hq β hβ
  refine ⟨δsrc, hδsrc, K, hK, ?_⟩
  intro Host instRankCompletionHost instRankCompletionHostDecEq S halphabet hindex horder
    hgood H ν hν hs
  subst a
  let instRankCompletionVertexNonempty : ∀ i, Nonempty (S.Vertex i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [S.class_card i]; exact S.order_pos)
  let P := S.hierarchy.prepareSuccessor M
  have hPregular : RegularCells P (fun _ => q) δ := hgood.1.prepareSuccessor M
  have hPbalance : BalancedProfiles P β := hgood.2.2.2.1.prepareSuccessor M
  have hPequitable : EquitableCells P := hgood.2.1.prepareSuccessor M
  have hprofile : Fintype.card (Profile S.Index (r + 2)
      (successorRankAlphabet r S.alphabet M)) =
      Nat.card (Profile (Fin t) (r + 2) (successorRankAlphabet r S.alphabet M)) := by
    have hi := card_profile S.Index (r + 2) (successorRankAlphabet r S.alphabet M)
    have ht : Nat.card (Profile (Fin t) (r + 2) (successorRankAlphabet r S.alphabet M)) =
        ∏ j ∈ Finset.Icc 1 (r + 2), successorRankAlphabet r S.alphabet M j ^ t.choose j := by
      simpa only [Fintype.card_eq_nat_card, Nat.card_fin] using
        card_profile (Fin t) (r + 2) (successorRankAlphabet r S.alphabet M)
    rw [hindex] at hi
    exact hi.trans ht.symm
  have hbudget' : β + ((Fintype.card S.Index).choose (r + 2) : ℝ) * δ (r + 2) *
      Fintype.card (Profile S.Index (r + 2) (successorRankAlphabet r S.alphabet M)) ≤ σ := by
    simpa only [hindex, hprofile] using hbudget
  obtain ⟨g, hg, hedit⟩ := hs.prepareSuccessor M
  obtain ⟨R, decode, htrunc, hreg, happ, hbalance, hsize, _hlocal, hglobal⟩ :=
    hcomplete S.Index hindex.le S.order horder S.Vertex S.class_card σ hbudget'
      P hPregular hPbalance g hg
  let f' : ∀ e : Face (r + 2) S.Index, LocalVertices S.Vertex e.val → Fin c :=
    fun e x => decode e (ofAssignment (P.restrict e.val) x) (R.topLabel e x)
  have hsecond (e : Face (r + 2) S.Index) :
      ((changedLabels (g e) (f' e)).card : ℝ) ≤
        (2 * c / M : ℝ) * (S.order : ℝ) ^ (r + 2) := by
    have hcard : Fintype.card (LocalVertices S.Vertex e.val) = S.order ^ (r + 2) := by
      simpa only [e.property] using LocalVertices.card_eq_pow S.class_card e.val
    simpa only [f', successorRankAlphabet_top, hcard, Nat.cast_pow] using hglobal e
  have htotal : (∑ e, ((changedLabels (S.rankSource H e) (f' e)).card : ℝ)) ≤
      (ν + 2 * c / M) * Fintype.card (Face (r + 2) S.Index) *
        (S.order : ℝ) ^ (r + 2) := by
    calc
      _ ≤ ∑ e : Face (r + 2) S.Index,
          (((changedLabels (S.rankSource H e) (g e)).card : ℝ) +
            (changedLabels (g e) (f' e)).card) :=
        Finset.sum_le_sum (fun e _ => rankExtension_edit_triangle _ _ _)
      _ = (∑ e, ((changedLabels (S.rankSource H e) (g e)).card : ℝ)) +
          ∑ e, ((changedLabels (g e) (f' e)).card : ℝ) := Finset.sum_add_distrib
      _ ≤ ν * Fintype.card (Face (r + 2) S.Index) * (S.order : ℝ) ^ (r + 2) +
          ∑ _e : Face (r + 2) S.Index, (2 * c / M : ℝ) * (S.order : ℝ) ^ (r + 2) :=
        add_le_add hedit (Finset.sum_le_sum (fun e _ => hsecond e))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hfull : ∀ p : Profile S.Index (r + 2) (successorRankAlphabet r S.alphabet M),
      (fiber R p).Nonempty := hbalance.fiber_nonempty hσ
  have hexact : EquitableCells R := by
    apply EquitableCells.of_truncate_and_top_sizes (r := r + 1) R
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

/-- Enlarged final errors retain the same actual hierarchy, decoder and source. -/
theorem RankApproximation.mono
    {S : RankHostGeometry.{u, v} r Host} {c M q : ℕ} {H : Finset Host → Fin c}
    {δ δ' : ℕ → ℝ} {σ ν σ' ν' : ℝ}
    (h : S.RankApproximation H M q δ σ ν)
    (hδ : ∀ j ∈ Finset.Icc 2 (r + 2), δ j ≤ δ' j) (hσ : σ ≤ σ') (hν : ν ≤ ν') :
    S.RankApproximation H M q δ' σ' ν' := by
  obtain ⟨R, decode, H', htrunc, hreg, heq, happ, hbalance, hfull, hdecode, hout, hedit⟩ := h
  exact ⟨R, decode, H', htrunc, hreg.mono_error hδ, heq, happ.mono_error hδ,
    hbalance.mono_error hσ, hfull, hdecode, hout, hedit.trans hν⟩

end SingletonTransfer.Regularity.RankHostGeometry
