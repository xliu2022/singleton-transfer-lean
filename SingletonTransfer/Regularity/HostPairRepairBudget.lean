module

public import SingletonTransfer.Regularity.HostCofacePartitionEnergy
public import SingletonTransfer.Regularity.FiniteHostState

/-!
# A uniform budget for actual pair-label repair

Actual pair errors and actual parent-collision triples control the decoded
raw-partition error. The resulting loss depends on the original source
colour count, not on the raw pair alphabet. A positive target gain fixes
the pair edit tolerance and a minimum old class count before that alphabet.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open WeightedKernel

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {V : Type u} [Fintype V] [DecidableEq V]
  {A : Type v} {B : Type w} {K : Type z}

/-- The actual full-host decoder error has mass at most 3nu+6/m.
Both inputs are actual counts or masses, with the same original denominator. -/
theorem mass_host_triple_decoder_errors_le
    (p : Finset V → A) (q : Finset V → B) (decode : B → A)
    (L L' : Finset V → K) (collision : Finset (Finset V))
    (hN : 0 < Fintype.card V) {ν : ℝ} {m : ℕ}
    (herrors : changedLabels p (decode ∘ q) ⊆
      (cofaceClosure (sourceEditGraph 2 L L') (by decide : 0 < 3)).edges ∪ collision)
    (hpair : 2 * ((changedLabels L L').card : ℝ) / (Fintype.card V : ℝ) ^ 2 ≤
      ν + 1 / (m : ℝ))
    (hcollision : mass (hostEdgeWeight 3) collision ≤ 3 / (m : ℝ)) :
    mass (hostEdgeWeight 3) (changedLabels p (decode ∘ q)) ≤ 3 * ν + 6 / (m : ℝ) := by
  have hcoface := mass_host_coface_source_edits_le L L' (by decide : 0 < 3) hN
  norm_num only [Nat.reduceSub, Nat.factorial, Nat.cast_ofNat, Nat.cast_mul] at hcoface
  have hmass := (mass_mono (hostEdgeWeight_nonneg 3) herrors).trans
    ((mass_union_le (hostEdgeWeight_nonneg 3) _ _).trans (add_le_add hcoface hcollision))
  calc
    _ ≤ 3 * (2 * ((changedLabels L L').card : ℝ) / (Fintype.card V : ℝ) ^ 2) +
        3 / (m : ℝ) := hmass
    _ ≤ 3 * (ν + 1 / (m : ℝ)) + 3 / (m : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hpair (by norm_num : (0 : ℝ) ≤ 3)) le_rfl
    _ = _ := by ring

variable [Fintype A] [Fintype B] {C : Type t} [Fintype C]

/-- An actual finite repair with this decoder mass has a bounded energy
loss for every unchanged original source, independently of pair alphabet K. -/
theorem partitionColourEnergy_host_pair_repair_le
    (p : Finset V → A) (q : Finset V → B) (decode : B → A) (H : Finset V → C)
    {ν : ℝ} {m : ℕ}
    (herrors : mass (hostEdgeWeight 3) (changedLabels p (decode ∘ q)) ≤
      3 * ν + 6 / (m : ℝ)) :
    partitionColourEnergy (hostEdgeWeight 3) p H ≤
      partitionColourEnergy (hostEdgeWeight 3) q H +
        6 * Fintype.card C * ν + 12 * Fintype.card C / (m : ℝ) := by
  have he := partitionColourEnergy_le_of_decoder_source_edit
    (hostEdgeWeight_nonneg 3) p q decode H H
  have hs : changedLabels H H = ∅ := by
    ext x
    simp only [mem_changedLabels, ne_self_iff_false, Finset.notMem_empty]
  have hz : mass (hostEdgeWeight (A := V) 3) ∅ = 0 := Finset.sum_empty
  rw [hs, hz, mul_zero, add_zero] at he
  have hb := mul_le_mul_of_nonneg_left herrors
    (by positivity : (0 : ℝ) ≤ 2 * Fintype.card C)
  calc
    _ ≤ partitionColourEnergy (hostEdgeWeight 3) q H +
        2 * Fintype.card C * (3 * ν + 6 / (m : ℝ)) := by linarith only [he, hb]
    _ = _ := by ring

omit [Fintype C] [DecidableEq V] in
/-- The same actual raw refinement and repair form a valid numerical Step,
so its loss is ready for the fixed-original-host stopping interface. -/
theorem fixedHostState_step_of_pair_repair
    {D : Type t} [Fintype D] {c : ℕ}
    (old : Finset V → D) (raw : Finset V → A) (repaired : Finset V → B)
    (decode : B → A) (H : Finset V → Fin c)
    (href : old.FactorsThrough raw) {ν : ℝ} {m : ℕ}
    (herrors : mass (hostEdgeWeight 3) (changedLabels raw (decode ∘ repaired)) ≤
      3 * ν + 6 / (m : ℝ)) :
    FixedHostState.Step (hostEdgeWeight 3)
      (FixedHostState.ofPartition old H) (FixedHostState.ofPartition raw H)
      (FixedHostState.ofPartition repaired H) (6 * c * ν + 12 * c / (m : ℝ)) := by
  apply FixedHostState.step_ofPartition _ old raw repaired H href decode
  have h := mul_le_mul_of_nonneg_left herrors (by positivity : (0 : ℝ) ≤ 2 * c)
  convert h using 1
  ring

end SingletonTransfer.Regularity.VertexRefinement

namespace SingletonTransfer.Regularity

/-- A desired positive gain selects the pair repair budget and minimum
class count before any later raw face alphabet or requested regularity. -/
theorem exists_uniform_pair_repair_loss_budget (c : ℕ) {gain : ℝ} (hg : 0 < gain) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      6 * c * ν + 12 * c / (m : ℝ) ≤ gain / 2 := by
  let ν : ℝ := gain / (24 * ((c : ℝ) + 1))
  have hν : 0 < ν := by dsimp [ν]; positivity
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (48 * ((c : ℝ) + 1) / gain)
  have hm₀pos : 0 < m₀ := by
    have hpos : (0 : ℝ) < 48 * ((c : ℝ) + 1) / gain := by positivity
    exact_mod_cast hpos.trans hm₀
  refine ⟨ν, hν, m₀, hm₀pos, ?_⟩
  intro m hm
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (hm₀pos.trans_le hm)
  have hlarge : 48 * ((c : ℝ) + 1) < (m : ℝ) * gain :=
    (div_lt_iff₀ hg).mp (hm₀.trans_le (Nat.cast_le.mpr hm))
  have hfirst : 6 * c * ν ≤ gain / 4 := by
    dsimp [ν]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 24 * ((c : ℝ) + 1))).mpr
    nlinarith
  have hsecond : 12 * c / (m : ℝ) ≤ gain / 4 := by
    apply (div_le_iff₀ hmpos).mpr
    nlinarith
  linarith only [hfirst, hsecond]

end SingletonTransfer.Regularity
