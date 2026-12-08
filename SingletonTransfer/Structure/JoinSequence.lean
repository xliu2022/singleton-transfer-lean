module

public import SingletonTransfer.Structure.JoinDensity
public import SingletonTransfer.Structure.JoinRounding
public import SingletonTransfer.Structure.EditEquiv

/-!
# The actual rounded finite join sequence

The construction preserves the data graph, adds exactly the prescribed
integer number of roots, and relabels the result onto its canonical finite
vertex set.  Its limiting density is proved from the finite collision bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Filter
open scoped Topology

abbrev RoundedJoinVertex (q : ℕ) (w b : ℝ) (n : ℕ) :=
  JoinVertex (Fin n) (fun _ : Fin q => Fin (roundedRootSize w b n))

theorem card_roundedJoinVertex (q : ℕ) (w b : ℝ) (n : ℕ) :
    Fintype.card (RoundedJoinVertex q w b n) = roundedJoinOrder q w b n := by
  simp [RoundedJoinVertex, JoinVertex, roundedJoinOrder]

def roundedJoinEquiv (q : ℕ) (w b : ℝ) (n : ℕ) :
    RoundedJoinVertex q w b n ≃ Fin (roundedJoinOrder q w b n) :=
  Fintype.equivFinOfCardEq (card_roundedJoinVertex q w b n)

def roundedJoin {k n : ℕ} (q : ℕ) (w b : ℝ) (B : KGraph k (Fin n)) :
    KGraph k (Fin (roundedJoinOrder q w b n)) :=
  (canonicalJoin B (fun _ : Fin q => Fin (roundedRootSize w b n))).relabel
    (roundedJoinEquiv q w b n)

@[simp] theorem uniformValue_roundedJoin {k n : ℕ} (q : ℕ) (w b : ℝ)
    (B : KGraph k (Fin n)) :
    (roundedJoin q w b B).uniformValue =
      (canonicalJoin B (fun _ : Fin q => Fin (roundedRootSize w b n))).uniformValue :=
  uniformValue_relabel_equiv _ _

theorem editDistance_roundedJoin {k n : ℕ} (q : ℕ) (w b : ℝ)
    (B C : KGraph k (Fin n)) :
    editDistance (roundedJoin q w b B) (roundedJoin q w b C) =
      editDistance (canonicalJoin B (fun _ : Fin q => Fin (roundedRootSize w b n)))
        (canonicalJoin C (fun _ : Fin q => Fin (roundedRootSize w b n))) :=
  editDistance_relabel_equiv _ _ _

theorem tendsto_uniformValue_roundedJoin {k q : ℕ} (hq : 0 < q)
    {w b : ℝ} (hw : 0 ≤ w) (hb : 0 < b) (hmass : b + (q : ℝ) * w = 1)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (B : (j : ℕ) → KGraph k (Fin (n j))) {a : ℝ}
    (hB : Tendsto (fun j => (B j).uniformValue) atTop (nhds a)) :
    Tendsto (fun j => (roundedJoin q w b (B j)).uniformValue) atTop
      (nhds (phiObjective q k a (1 - b))) := by
  let M (j : ℕ) := roundedRootSize w b (n j)
  let N (j : ℕ) := roundedJoinOrder q w b (n j)
  let s (j : ℕ) : ℝ := (q : ℝ) * M j / N j
  have hs : Tendsto s atTop (nhds (1 - b)) := by
    have h := (tendsto_root_div_roundedJoinOrder q hw hb hmass hn).const_mul (q : ℝ)
    have he : (q : ℝ) * w = 1 - b := by linarith only [hmass]
    simpa only [he, mul_div_assoc, s, M, N] using h
  have hobj : Tendsto (fun j => phiObjective q k (B j).uniformValue (s j)) atTop
      (nhds (phiObjective q k a (1 - b))) := by
    exact ((continuous_bernstein q k).continuousAt.tendsto.comp hs).sub
      ((tendsto_const_nhds.sub hB).mul ((tendsto_const_nhds.sub hs).pow k))
  have herr : Tendsto (fun j => (k.choose 2 : ℝ) / N j) atTop (nhds 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat.comp
      (tendsto_roundedJoinOrder q w b hn)).const_mul (k.choose 2 : ℝ)
    simpa only [Function.comp_apply, mul_zero, mul_one_div, N] using h
  have hbds : ∀ᶠ j in atTop,
      phiObjective q k (B j).uniformValue (s j) - (k.choose 2 : ℝ) / N j ≤
        (roundedJoin q w b (B j)).uniformValue ∧
      (roundedJoin q w b (B j)).uniformValue ≤ phiObjective q k (B j).uniformValue (s j) := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    let : Nonempty (Fin (n j)) := ⟨⟨0, by omega⟩⟩
    have h := uniformValue_canonicalJoin_objective_bounds
      (R := fun _ : Fin q => Fin (M j)) (B j) hq (M j) (fun _ => Fintype.card_fin _)
    simpa only [uniformValue_roundedJoin, card_roundedJoinVertex, M, N, s] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hobj.sub herr) hobj
    (hbds.mono fun _ h => h.1) (hbds.mono fun _ h => h.2)

end SingletonTransfer.KGraph
