module

public import SingletonTransfer.Structure.JoinDataAdjustment

/-!
# Lemma 4.3 with unequal data orders

Excess vertices are actually deleted from the larger data hypergraph.
Reassigning these vertices to one root class retains the common ambient
order, and costs a vanishing edit distance.  The comparison therefore
has the same two sharp limiting coefficients as for equal data orders.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter
open scoped Topology BigOperators
attribute [local instance] Classical.propDecidable

universe u v w z t

theorem abs_editDistance_four_graph_difference_le {k : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] (G H G' H' : KGraph k V) :
    |editDistance G H - editDistance G' H'| ≤ editDistance G G' + editDistance H H' := by
  have h₁ := editDistance_triangle G G' H
  have h₂ := editDistance_triangle G' H' H
  have h₃ := editDistance_triangle G' G H'
  have h₄ := editDistance_triangle G H H'
  rw [editDistance_comm H' H] at h₂
  rw [editDistance_comm G' G] at h₃
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁, h₂], by linarith only [h₃, h₄]⟩

theorem tendsto_natMin_div {a b N : ℕ → ℕ} {p : ℝ}
    (ha : Tendsto (fun j => (a j : ℝ) / N j) atTop (nhds p))
    (hb : Tendsto (fun j => (b j : ℝ) / N j) atTop (nhds p)) :
    Tendsto (fun j => ((min (a j) (b j) : ℕ) : ℝ) / N j) atTop (nhds p) := by
  simpa only [min_self, Nat.cast_min, min_div_div_right (Nat.cast_nonneg _)] using ha.min hb

theorem tendsto_natSub_div_zero {a s N : ℕ → ℕ} {p : ℝ}
    (ha : Tendsto (fun j => (a j : ℝ) / N j) atTop (nhds p))
    (hs : Tendsto (fun j => (s j : ℝ) / N j) atTop (nhds p)) :
    Tendsto (fun j => ((a j - s j : ℕ) : ℝ) / N j) atTop (nhds 0) := by
  simpa only [natSub_div_eq_max, sub_self, max_self] using
    (ha.sub hs).max (tendsto_const_nhds (x := (0 : ℝ)))

section Finite

variable {k : ℕ} {D : Type u} {E : Type v} {I : Type w}
  {R : I → Type z} {T : I → Type t}
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]

def adjustedJoinComparisonEquiv (S : Finset D) (U : Finset E) (i₀ : I)
    (f : U ≃ S) (e : JoinVertex E T ≃ JoinVertex D R) :
    JoinVertex S (adjustedJoinRoots (R := T) U i₀) ≃
      JoinVertex S (adjustedJoinRoots (R := R) S i₀) :=
  (joinDataEquiv f).symm.trans ((adjustedJoinVertexEquiv U i₀).trans
    (e.trans (adjustedJoinVertexEquiv S i₀).symm))

theorem editDistance_adjustedJoin_comparison (B : KGraph k D) (C : KGraph k E)
    (S : Finset D) (U : Finset E) (i₀ : I) (f : U ≃ S)
    (e : JoinVertex E T ≃ JoinVertex D R) :
    editDistance (canonicalJoin (B.induce S) (adjustedJoinRoots (R := R) S i₀))
      ((canonicalJoin ((C.induce U).relabel f) (adjustedJoinRoots (R := T) U i₀)).relabel
        (adjustedJoinComparisonEquiv S U i₀ f e)) =
      editDistance (adjustedJoin (R := R) B S i₀) ((adjustedJoin (R := T) C U i₀).relabel e) := by
  have hright : ((canonicalJoin ((C.induce U).relabel f)
      (adjustedJoinRoots (R := T) U i₀)).relabel
      (adjustedJoinComparisonEquiv S U i₀ f e)).relabel
      (adjustedJoinVertexEquiv (R := R) S i₀) =
      (adjustedJoin (R := T) C U i₀).relabel e := by
    rw [canonicalJoin_relabel_data, relabel_comp_equiv, relabel_comp_equiv,
      ← canonicalJoin_adjustedJoinVertexEquiv, relabel_comp_equiv]
    congr 1
    ext x
    simp only [adjustedJoinComparisonEquiv, Equiv.trans_apply,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [← editDistance_relabel_equiv _ _ (adjustedJoinVertexEquiv (R := R) S i₀),
    canonicalJoin_adjustedJoinVertexEquiv, hright]

theorem abs_editDistance_adjustedJoins_sub_le [Nonempty D] [Nonempty E]
    (B : KGraph k D) (C : KGraph k E) (S : Finset D) (U : Finset E)
    (i₀ : I) (e : JoinVertex E T ≃ JoinVertex D R) (hk : 0 < k) :
    |editDistance (canonicalJoin B R) ((canonicalJoin C T).relabel e) -
      editDistance (adjustedJoin (R := R) B S i₀) ((adjustedJoin (R := T) C U i₀).relabel e)| ≤
      (k : ℝ) / Fintype.card (JoinVertex D R) * (Fintype.card D - S.card : ℕ) +
      (k : ℝ) / Fintype.card (JoinVertex D R) * (Fintype.card E - U.card : ℕ) := by
  have h := abs_editDistance_four_graph_difference_le (canonicalJoin B R) ((canonicalJoin C T).relabel e)
    (adjustedJoin (R := R) B S i₀) ((adjustedJoin (R := T) C U i₀).relabel e)
  rw [editDistance_relabel_equiv] at h
  apply h.trans
  apply add_le_add (editDistance_adjustedJoin_le B S i₀ hk)
  have hc := editDistance_adjustedJoin_le (R := T) C U i₀ hk
  simpa only [Fintype.card_congr e] using hc

end Finite

theorem tendsto_adjustedJoinRoots_div
    {I : Type u} [Fintype I] [DecidableEq I]
    (D : ℕ → Type v) (R : ℕ → I → Type w)
    [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    [∀ j i, Fintype (R j i)] [∀ j i, DecidableEq (R j i)]
    (S : ∀ j, Finset (D j)) (i₀ i : I) {N : ℕ → ℕ} {w : ℝ}
    (hr : Tendsto (fun j => (Fintype.card (R j i) : ℝ) / N j) atTop (nhds w))
    (hdel : Tendsto (fun j => ((Fintype.card (D j) - (S j).card : ℕ) : ℝ) / N j)
      atTop (nhds 0)) :
    Tendsto (fun j => (Fintype.card (adjustedJoinRoots (R := R j) (S j) i₀ i) : ℝ) /
      N j) atTop (nhds w) := by
  have hup := hr.add hdel
  rw [add_zero] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hr hup
  · intro j
    have hle : (Fintype.card (R j i) : ℝ) ≤
        Fintype.card (adjustedJoinRoots (R := R j) (S j) i₀ i) :=
      Nat.cast_le.mpr (card_root_le_adjustedJoinRoots (R := R j) (S j) i₀ i)
    exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg (N j))
  · intro j
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (card_adjustedJoinRoots_le (R := R j) (S j) i₀ i) (Nat.cast_nonneg (N j))

/-- The general-order form of Lemma 4.3.  Both data graphs are restricted
to any retained vertex sets of the smaller original order.  Thus only
the larger data graph loses vertices, and the conclusion holds for every
choice of those deleted vertices and every data identification. -/
theorem exists_unequal_canonicalJoin_edit_errors
    {I : Type u} [Fintype I] [DecidableEq I]
    {m : ℕ} (hm : 0 < m) (hq : m + 2 ≤ Fintype.card I)
    {w b : ℝ} (hw : 0 < w) (hb : 0 < b)
    (D : ℕ → Type v) (E : ℕ → Type t)
    (R : ℕ → I → Type w) (T : ℕ → I → Type z)
    [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
    [∀ j i, Fintype (R j i)] [∀ j i, DecidableEq (R j i)]
    [∀ j i, Fintype (T j i)] [∀ j i, DecidableEq (T j i)]
    (e : ∀ j, JoinVertex (E j) (T j) ≃ JoinVertex (D j) (R j))
    (hN : Tendsto (fun j => Fintype.card (JoinVertex (D j) (R j))) atTop atTop)
    (hd : Tendsto (fun j => (Fintype.card (D j) : ℝ) /
      Fintype.card (JoinVertex (D j) (R j))) atTop (nhds b))
    (he : Tendsto (fun j => (Fintype.card (E j) : ℝ) /
      Fintype.card (JoinVertex (D j) (R j))) atTop (nhds b))
    (hr : ∀ i, Tendsto (fun j => (Fintype.card (R j i) : ℝ) /
      Fintype.card (JoinVertex (D j) (R j))) atTop (nhds w))
    (ht : ∀ i, Tendsto (fun j => (Fintype.card (T j i) : ℝ) /
      Fintype.card (JoinVertex (D j) (R j))) atTop (nhds w))
    (B : ∀ j, KGraph (m + 2) (D j)) (C : ∀ j, KGraph (m + 2) (E j))
    (S : ∀ j, Finset (D j)) (U : ∀ j, Finset (E j))
    (hS : ∀ j, (S j).card = min (Fintype.card (D j)) (Fintype.card (E j)))
    (hU : ∀ j, (U j).card = min (Fintype.card (D j)) (Fintype.card (E j)))
    (f : ∀ j, U j ≃ S j) :
    ∃ ε η : ℕ → ℝ,
      Tendsto ε atTop (nhds 0) ∧ Tendsto η atTop (nhds 0) ∧
      (∀ j, 0 ≤ ε j ∧ 0 ≤ η j) ∧ ∀ᶠ j in atTop,
        editDistance (canonicalJoin (B j) (R j))
            ((canonicalJoin (C j) (T j)).relabel (e j)) ≤
          b ^ (m + 2) * editDistance ((B j).induce (S j))
            (((C j).induce (U j)).relabel (f j)) + ε j ∧
        editDistance ((B j).induce (S j)) (((C j).induce (U j)).relabel (f j)) ≤
          limitingJoinEditCoefficient m (Fintype.card I) w b *
            editDistance (canonicalJoin (B j) (R j))
              ((canonicalJoin (C j) (T j)).relabel (e j)) + η j := by
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let i₀ : I := Classical.choice ‹Nonempty I›
  let N j := Fintype.card (JoinVertex (D j) (R j))
  let RA j := adjustedJoinRoots (R := R j) (S j) i₀
  let RB j := adjustedJoinRoots (R := T j) (U j) i₀
  have hSratio : Tendsto (fun j => ((S j).card : ℝ) / N j) atTop (nhds b) := by
    simpa only [hS] using tendsto_natMin_div hd he
  have hUratio : Tendsto (fun j => ((U j).card : ℝ) / N j) atTop (nhds b) := by
    simpa only [hU] using tendsto_natMin_div hd he
  have hdelD := tendsto_natSub_div_zero hd hSratio
  have hdelE := tendsto_natSub_div_zero he hUratio
  have hRA i : Tendsto (fun j => (Fintype.card (RA j i) : ℝ) / N j) atTop (nhds w) :=
    tendsto_adjustedJoinRoots_div D R S i₀ i (hr i) hdelD
  have hRB i : Tendsto (fun j => (Fintype.card (RB j i) : ℝ) / N j) atTop (nhds w) :=
    tendsto_adjustedJoinRoots_div E T U i₀ i (ht i) hdelE
  have hNa : Tendsto (fun j => Fintype.card (JoinVertex (S j) (RA j))) atTop atTop := by
    simpa only [RA, card_adjustedJoinVertex] using hN
  have hda : Tendsto (fun j => (Fintype.card (S j) : ℝ) /
      Fintype.card (JoinVertex (S j) (RA j))) atTop (nhds b) := by
    simpa only [Fintype.card_coe, RA, card_adjustedJoinVertex] using hSratio
  have hra i : Tendsto (fun j => (Fintype.card (RA j i) : ℝ) /
      Fintype.card (JoinVertex (S j) (RA j))) atTop (nhds w) := by
    simpa only [RA, card_adjustedJoinVertex] using hRA i
  have hrb i : Tendsto (fun j => (Fintype.card (RB j i) : ℝ) /
      Fintype.card (JoinVertex (S j) (RA j))) atTop (nhds w) := by
    simpa only [RA, card_adjustedJoinVertex] using hRB i
  obtain ⟨ε, η, hε, hη, hnonneg, hbound⟩ := exists_canonicalJoin_edit_errors hm hq hw hb
    (fun j => ↥(S j)) RA RB
    (fun j => adjustedJoinComparisonEquiv (S j) (U j) i₀ (f j) (e j))
    hNa hda hra hrb (fun j => (B j).induce (S j))
      (fun j => ((C j).induce (U j)).relabel (f j))
  let L := limitingJoinEditCoefficient m (Fintype.card I) w b
  have hL : 0 ≤ L := by dsimp [L, limitingJoinEditCoefficient]; positivity
  let Δ j : ℝ := (m + 2 : ℕ) / N j * (Fintype.card (D j) - (S j).card : ℕ) +
    (m + 2 : ℕ) / N j * (Fintype.card (E j) - (U j).card : ℕ)
  have hΔ : Tendsto Δ atTop (nhds 0) := by
    have h := (hdelD.const_mul (m + 2 : ℝ)).add (hdelE.const_mul (m + 2 : ℝ))
    simpa only [Δ, Nat.cast_add, Nat.cast_ofNat, mul_zero, add_zero,
      div_mul_eq_mul_div, mul_div_assoc] using h
  have hΔnonneg (j : ℕ) : 0 ≤ Δ j := by dsimp only [Δ]; positivity
  refine ⟨fun j => ε j + Δ j, fun j => η j + L * Δ j, ?_, ?_, ?_, ?_⟩
  · simpa only [add_zero] using hε.add hΔ
  · simpa only [mul_zero, add_zero] using hη.add (hΔ.const_mul L)
  · intro j
    exact ⟨add_nonneg (hnonneg j).1 (hΔnonneg j),
      add_nonneg (hnonneg j).2 (mul_nonneg hL (hΔnonneg j))⟩
  · filter_upwards [hbound,
      (tendsto_nat_of_pos_ratio hb hN hd).eventually (eventually_ge_atTop 1),
      (tendsto_nat_of_pos_ratio hb hN he).eventually (eventually_ge_atTop 1)]
      with j hj hdj hej
    let : Nonempty (D j) := Fintype.card_pos_iff.mp (by omega)
    let : Nonempty (E j) := Fintype.card_pos_iff.mp (by omega)
    have hdiff := abs_editDistance_adjustedJoins_sub_le (B j) (C j) (S j) (U j)
      i₀ (e j) (by omega : 0 < m + 2)
    change |_ - _| ≤ Δ j at hdiff
    obtain ⟨hforward, hbackward⟩ := abs_sub_le_iff.mp hdiff
    change _ ≤ b ^ (m + 2) * _ + ε j ∧ _ ≤ L * _ + η j at hj
    rw [editDistance_adjustedJoin_comparison] at hj
    constructor
    · linarith only [hj.1, hforward]
    · have hmul := mul_le_mul_of_nonneg_left hbackward hL
      nlinarith only [hj.2, hmul]

end SingletonTransfer.KGraph
