module

public import SingletonTransfer.Structure.PartitionJoinEquiv
public import SingletonTransfer.Structure.DataRecoveryCleanup
public import SingletonTransfer.Structure.JoinFreeness

/-!
# The actual hom-free join obtained from a recovered partition

The data graph is a spanning hom-free subgraph of the actual induced region.
Its join lives on the original ambient vertex set, is genuinely H-free,
and changes only the deleted data edges beyond the recovery loss.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u v w
variable {k q : ℕ} {ι : Type u} {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
  {V : Type w} [Fintype V] [DecidableEq V]

def recoveredData (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (G : KGraph k V) (label : V → Option (Fin q)) : KGraph k (labelFiber label none) :=
  homFreeCoreOn F hF (G.induce (labelFiber label none))

def recoveredJoin (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (G : KGraph k V) (label : V → Option (Fin q)) : KGraph k V :=
  partitionJoinOn label (recoveredData F hF G label)

omit [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem recoveredData_spec (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (G : KGraph k V) (label : V → Option (Fin q)) :
    (recoveredData F hF G label).edges ⊆ (G.induce (labelFiber label none)).edges ∧
      HomFreeFamily F (recoveredData F hF G label) :=
  ⟨(homFreeCoreOn_spec F hF _).1, (homFreeCoreOn_spec F hF _).2.1⟩

theorem recoveredJoin_homFree [Fintype ι] [Nonempty ι]
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hk : 3 ≤ k) (hq : Structure.forbiddenThreshold k C ≤ q)
    (G : KGraph k V) (label : V → Option (Fin q)) :
    ¬ Nonempty (Hom (Structure.forbiddenGraph F hF hk q hq) (recoveredJoin F hF G label)) := by
  unfold recoveredJoin
  rw [← canonicalJoin_partitionVertexEquiv]
  rintro ⟨f⟩
  exact Structure.canonicalJoin_not_hom_forbiddenGraph F hF hk hq
    (recoveredData F hF G label) (recoveredData_spec F hF G label).2
    (fun i => labelFiber label (some i))
    ⟨(relabelInverseEmbedding
      (canonicalJoin (recoveredData F hF G label) (fun i => labelFiber label (some i)))
      (partitionVertexEquiv label)).toHom.comp f⟩

omit [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem labeledEditDistance_partitionJoin_recoveredJoin
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (G : KGraph k V) (label : V → Option (Fin q)) :
    labeledEditDistance (partitionJoin label G) (recoveredJoin F hF G label) =
      (k.factorial : ℝ) *
        (((G.induce (labelFiber label none)).edges \ (recoveredData F hF G label).edges).card : ℝ) /
          (Fintype.card V : ℝ) ^ k := by
  rw [← partitionJoinOn_induce label G]
  change labeledEditDistance
    (partitionJoinOn label (G.induce (labelFiber label none)))
    (partitionJoinOn label (recoveredData F hF G label)) = _
  rw [labeledEditDistance, edgeDisagreement_partitionJoinOn,
    edgeDisagreement_eq_sdiff_of_subset _ _ (recoveredData_spec F hF G label).1, editScale]
  ring

omit [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem labeledEditDistance_triangle (G H J : KGraph k V) :
    labeledEditDistance G J ≤ labeledEditDistance G H + labeledEditDistance H J := by
  have h : (edgeDisagreement G J : ℝ) ≤ edgeDisagreement G H + edgeDisagreement H J := by
    exact_mod_cast edgeDisagreement_triangle G H J
  simpa only [labeledEditDistance, mul_add] using
    mul_le_mul_of_nonneg_left h (editScale_nonneg (k := k) (V := V))

omit [Fintype V] [DecidableEq V] [∀ i, DecidableEq (C i)] in
/-- The complete clean join differs from the original graph by a vanishing
actual labelled edit distance, once the genuine finite recovery loss vanishes. -/
theorem tendsto_labeledEditDistance_recoveredJoin
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) {h : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    {N : ℕ → ℕ} (G : (j : ℕ) → KGraph k (Fin (N j))) (w : ℝ)
    (label : (j : ℕ) → Fin (N j) → Option (Fin q))
    (hN : Tendsto N atTop atTop) (hb : 0 < 1 - (q : ℝ) * w)
    (hL : Tendsto (fun j => partitionRecoveryLoss (homImageFamily F h) (G j) w (label j))
      atTop (nhds 0)) :
    Tendsto (fun j => labeledEditDistance (G j) (recoveredJoin F hF (G j) (label j)))
      atTop (nhds 0) := by
  have hd₀ := tendsto_dataCore_deletion_of_recoveryLoss F hk hF hsize G w label hN hb hL
  have hd := hd₀.const_mul (k.factorial : ℝ)
  rw [mul_zero] at hd
  have hclean : Tendsto (fun j => labeledEditDistance (partitionJoin (label j) (G j))
      (recoveredJoin F hF (G j) (label j))) atTop (nhds 0) := by
    simpa only [labeledEditDistance_partitionJoin_recoveredJoin, Fintype.card_fin,
      recoveredData, mul_div_assoc] using hd
  have hpart := tendsto_edit_of_recoveryLoss (homImageFamily F h) G w label hL
  have htotal := hpart.add hclean
  rw [zero_add] at htotal
  exact squeeze_zero (fun j => mul_nonneg editScale_nonneg (Nat.cast_nonneg _))
    (fun j => labeledEditDistance_triangle (G j) (partitionJoin (label j) (G j))
      (recoveredJoin F hF (G j) (label j))) htotal

end SingletonTransfer.KGraph
