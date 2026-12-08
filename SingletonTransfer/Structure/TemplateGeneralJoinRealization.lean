module

public import SingletonTransfer.Structure.TemplateJoinLimits

/-!
# Actual joined template realizations with arbitrary root class orders

The root classes retain their original finite types and may have different
orders. Their limiting proportions and the data proportion determine the
joined class frequencies, independently of the ambient relabelling.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.FiniteWeightedTemplate

open KGraph Palette WeightedKernel Filter
open scoped BigOperators Topology

attribute [local instance] Classical.propDecidable

universe u
variable {k q d N : ℕ} {R : Fin q → Type u}
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

def generalJoinLabel (T : FiniteWeightedTemplate k)
    (label : Fin d → Fin T.classCount) (e : JoinVertex (Fin d) R ≃ Fin N) :
    Fin N → Fin (T.classCount+q) := T.joinLabel label ∘ e.symm

theorem canonicalJoin_realize_relabel (T : FiniteWeightedTemplate k)
    (label : Fin d → Fin T.classCount) (e : JoinVertex (Fin d) R ≃ Fin N)
    (b w : ℝ) (hb : 0 < b) (hw : 0 < w) (hmass : b + q*w = 1) :
    (canonicalJoin (T.realize label) R).relabel e =
      (T.join q b w hb hw hmass).realize (T.generalJoinLabel label e) := by
  change (canonicalJoin (T.realizeOn label) R).relabel e =
    (T.join q b w hb hw hmass).realizeOn _
  exact (congrArg (fun G => G.relabel e)
    (T.realizeOn_joinLabel label q b w hb hw hmass R).symm).trans
      ((T.join q b w hb hw hmass).realizeOn_relabel (T.joinLabel label) e)

omit [∀ i, DecidableEq (R i)] in
theorem pushWeight_generalJoinLabel (T : FiniteWeightedTemplate k)
    (label : Fin d → Fin T.classCount) (e : JoinVertex (Fin d) R ≃ Fin N) (hd : 0 < d) :
    pushWeight (T.generalJoinLabel label e) (uniformFinWeight N) =
      (Sum.elim
        (fun c => ((d : ℝ) / N) * pushWeight label (uniformFinWeight d) c)
        (fun i : Fin q => (Fintype.card (R i) : ℝ) / N)) ∘ finSumFinEquiv.symm := by
  have hcard : Fintype.card (JoinVertex (Fin d) R) = N :=
    (Fintype.card_congr e).trans (Fintype.card_fin N)
  have he := pushWeight_equiv_uniform e.symm
  simp only [Fintype.card_fin, hcard] at he
  unfold generalJoinLabel
  rw [pushWeight_comp]
  change pushWeight (T.joinLabel label)
    (pushWeight e.symm (fun _ => (1 : ℝ) / N)) = _
  rw [he]
  unfold joinLabel
  rw [pushWeight_comp, pushWeight_comp]
  have hj := pushWeight_joinCollapse_uniform (D := Fin d) (R := R)
  simp only [hcard] at hj
  rw [hj, pushWeight_sum_map, pushWeight_constant_rescale label N hd]
  funext c
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective c
  rw [pushWeight_equiv_apply]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

omit [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem tendsto_generalJoinLabel_proportions
    (T : FiniteWeightedTemplate k) (q : ℕ)
    {b w : ℝ} (hb : 0 < b) (hw : 0 < w) (hmass : b + q*w = 1)
    {D N : ℕ → ℕ} (R : ℕ → Fin q → Type u)
    [∀ j i, Fintype (R j i)] [∀ j i, DecidableEq (R j i)]
    (e : ∀ j, JoinVertex (Fin (D j)) (R j) ≃ Fin (N j))
    (hD : Tendsto D atTop atTop)
    (hd : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 b))
    (hr : ∀ i, Tendsto (fun j => (Fintype.card (R j i) : ℝ) / N j) atTop (𝓝 w))
    (label : ∀ j, Fin (D j) → Fin T.classCount)
    (hlabel : ∀ c, Tendsto (fun j => pushWeight (label j) (uniformFinWeight (D j)) c)
      atTop (𝓝 (T.weight c))) (c : Fin (T.classCount+q)) :
    Tendsto (fun j => pushWeight (T.generalJoinLabel (label j) (e j))
      (uniformFinWeight (N j)) c) atTop (𝓝 ((T.join q b w hb hw hmass).weight c)) := by
  have he : ∀ᶠ j in atTop, pushWeight (T.generalJoinLabel (label j) (e j))
      (uniformFinWeight (N j)) c =
      Sum.elim
        (fun a => ((D j : ℝ) / N j) * pushWeight (label j) (uniformFinWeight (D j)) a)
        (fun i : Fin q => (Fintype.card (R j i) : ℝ) / N j) (finSumFinEquiv.symm c) := by
    filter_upwards [hD.eventually (eventually_ge_atTop 1)] with j hj
    exact congrFun (T.pushWeight_generalJoinLabel (label j) (e j) (by omega)) c
  apply (tendsto_congr' he).mpr
  change Tendsto _ atTop
    (𝓝 (Sum.elim (fun a => b*T.weight a) (fun _ => w) (finSumFinEquiv.symm c)))
  cases finSumFinEquiv.symm c with
  | inl a => exact hd.mul (hlabel a)
  | inr i => exact hr i

omit [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
/-- Joining the actual canonical data template to arbitrary asymptotically
correct root classes is edit-equivalent to the canonical joined template. -/
theorem tendsto_editDistance_generalJoin_realization
    (T : FiniteWeightedTemplate k) (hk : 0 < k) (q : ℕ)
    {b w : ℝ} (hb : 0 < b) (hw : 0 < w) (hmass : b + q*w = 1)
    {D N : ℕ → ℕ} (R : ℕ → Fin q → Type u)
    [∀ j i, Fintype (R j i)] [∀ j i, DecidableEq (R j i)]
    (e : ∀ j, JoinVertex (Fin (D j)) (R j) ≃ Fin (N j))
    (hD : Tendsto D atTop atTop) (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 b))
    (hr : ∀ i, Tendsto (fun j => (Fintype.card (R j i) : ℝ) / N j) atTop (𝓝 w)) :
    Tendsto (fun j => editDistance
      ((canonicalJoin (T.realization (D j)) (R j)).relabel (e j))
      ((T.join q b w hb hw hmass).realization (N j))) atTop (𝓝 0) := by
  have h := (T.join q b w hb hw hmass).tendsto_editDistance_realize_of_proportions hk hN
    (fun j => T.generalJoinLabel (T.canonicalLabel (D j)) (e j))
    (fun j => (T.join q b w hb hw hmass).canonicalLabel (N j))
    (T.tendsto_generalJoinLabel_proportions q hb hw hmass R e hD hd hr
      (fun j => T.canonicalLabel (D j))
      (fun c => (T.tendsto_canonicalLabel_proportions c).comp hD))
    (fun c => ((T.join q b w hb hw hmass).tendsto_canonicalLabel_proportions c).comp hN)
  apply h.congr
  intro j
  exact congrArg (fun G => editDistance G ((T.join q b w hb hw hmass).realization (N j)))
    (T.canonicalJoin_realize_relabel (T.canonicalLabel (D j)) (e j) b w hb hw hmass).symm

end SingletonTransfer.Structure.FiniteWeightedTemplate
