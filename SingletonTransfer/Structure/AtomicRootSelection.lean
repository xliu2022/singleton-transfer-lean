module

public import SingletonTransfer.Structure.CollisionStability
public import Mathlib.Data.Set.Card

/-!
# Recovering persistent atoms from root selections

Finite samples have `q` root slots.  Every persistent positive atom must
eventually occupy a slot when all data weights tend to zero.  If residual
weights vanish and every root-slot weight tends to the same positive `w`,
there are exactly `q` atoms, all of mass `w`.  The proof does not assume
finiteness of the atom index type.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open Filter
open scoped Topology

attribute [local instance] Classical.propDecidable

variable {I : Type*} [DecidableEq I] {q : ℕ}

def capturedAtoms (root : Fin q → Option I) : Finset I :=
  Finset.univ.biUnion (fun r => (root r).toFinset)

@[simp] theorem mem_capturedAtoms (root : Fin q → Option I) (i : I) :
    i ∈ capturedAtoms root ↔ ∃ r, root r = some i := by
  simp [capturedAtoms]

theorem card_capturedAtoms_le (root : Fin q → Option I) :
    (capturedAtoms root).card ≤ q := by
  calc
    _ ≤ ∑ r : Fin q, (root r).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin q, 1 := Finset.sum_le_sum fun r _ => by cases root r <;> simp
    _ = q := by simp

omit [DecidableEq I] in
theorem finite_of_eventually_captured
    (selected : ℕ → Finset I) (hcard : ∀ j, (selected j).card ≤ q)
    (hcapture : ∀ i : I, ∀ᶠ j in atTop, i ∈ selected j) :
    Finite I ∧ Nat.card I ≤ q := by
  have hfiniteSubset (S : Finset I) : S.card ≤ q := by
    have hs : ∀ᶠ j in atTop, ∀ i ∈ S, i ∈ selected j :=
      (Filter.eventually_all_finset S).mpr (fun i _ => hcapture i)
    obtain ⟨j, hj⟩ := hs.exists
    exact (Finset.card_le_card hj).trans (hcard j)
  have hfinite : (Set.univ : Set I).Finite := by
    by_contra h
    obtain ⟨S, _, hS⟩ := (show (Set.univ : Set I).Infinite from h).exists_subset_card_eq (q + 1)
    have hbound := hfiniteSubset S
    omega
  let : Finite I := Set.finite_univ_iff.mp hfinite
  let : Fintype I := Fintype.ofFinite I
  exact ⟨inferInstance, by simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using
    (hfiniteSubset Finset.univ)⟩

/-- A persistent positive weight cannot remain among weights tending to zero. -/
theorem eventually_captured_of_positive_limit
    (selected : ℕ → Finset I) (i : I) {a : ℝ} (ha : 0 < a)
    {weight outside : ℕ → ℝ}
    (hw : Tendsto weight atTop (nhds a)) (ho : Tendsto outside atTop (nhds 0))
    (hbound : ∀ j, i ∉ selected j → weight j ≤ outside j) :
    ∀ᶠ j in atTop, i ∈ selected j := by
  filter_upwards [hw.eventually (eventually_gt_nhds (half_lt_self ha)),
    ho.eventually (eventually_lt_nhds (half_pos ha))] with j hj hsmall
  by_contra h
  have := hbound j h
  linarith

/-- Selecting among finitely many sequences with the same limit preserves it. -/
theorem tendsto_of_eventually_eq_finite_choice
    {R : Type*} [Finite R] (z : ℕ → R → ℝ) {w : ℝ}
    (hz : ∀ r, Tendsto (fun j => z j r) atTop (nhds w))
    {f : ℕ → ℝ} (hf : ∀ᶠ j in atTop, ∃ r, f j = z j r) :
    Tendsto f atTop (nhds w) := by
  intro S hS
  have h := Filter.eventually_all.mpr (fun r => (hz r).eventually hS)
  change ∀ᶠ j in atTop, f j ∈ S
  filter_upwards [h, hf] with j hj heq
  obtain ⟨r, hr⟩ := heq
  rw [hr]
  exact hj r

/-- The deterministic atom-identification step in Claim 3.6. Root slots
may permute with the sample order; no limiting labelling is assumed. -/
theorem atomic_root_identification
    (root : ℕ → Fin q → Option I)
    (hinj : ∀ j r s i, root j r = some i → root j s = some i → r = s)
    (a : I → ℝ) (normalizer residual : ℕ → ℝ) (z : ℕ → Fin q → ℝ)
    (hnorm : Tendsto normalizer atTop (nhds 1))
    (hres : Tendsto residual atTop (nhds 0))
    {w : ℝ} (hw : 0 < w) (hz : ∀ r, Tendsto (fun j => z j r) atTop (nhds w))
    (hatom : ∀ j r i, root j r = some i → z j r = a i / normalizer j)
    (hresidual : ∀ j r, root j r = none → z j r ≤ residual j)
    (hcapture : ∀ i, ∀ᶠ j in atTop, ∃ r, root j r = some i) :
    Nonempty (I ≃ Fin q) ∧ ∀ i, a i = w := by
  have hcapt (i : I) : ∀ᶠ j in atTop, i ∈ capturedAtoms (root j) := by
    simpa only [mem_capturedAtoms] using hcapture i
  obtain ⟨hfin, hcard⟩ := finite_of_eventually_captured
    (fun j => capturedAtoms (root j)) (fun j => card_capturedAtoms_le _) hcapt
  let : Finite I := hfin
  let : Fintype I := Fintype.ofFinite I
  have hall : ∀ᶠ j in atTop, ∀ r, ∃ i, root j r = some i := by
    have hroot : ∀ᶠ j in atTop, ∀ r, w / 2 < z j r :=
      Filter.eventually_all.mpr (fun r => (hz r).eventually
        (eventually_gt_nhds (half_lt_self hw)))
    filter_upwards [hroot, hres.eventually (eventually_lt_nhds (half_pos hw))] with j hj hr r
    cases he : root j r with
    | none =>
        have hh := hresidual j r he
        have hp := hj r
        linarith
    | some i => exact ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hall.exists
  choose f hf using hj
  have hfi : Function.Injective f := by
    intro r s he
    exact hinj j r s (f r) (hf r) (he ▸ hf s)
  have hge : q ≤ Fintype.card I := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hfi
  have hcardEq : Fintype.card I = q := by
    rw [Nat.card_eq_fintype_card] at hcard
    omega
  refine ⟨⟨Fintype.equivFinOfCardEq hcardEq⟩, ?_⟩
  intro i
  have hchoice : Tendsto (fun j => a i / normalizer j) atTop (nhds w) :=
    tendsto_of_eventually_eq_finite_choice z hz ((hcapture i).mono fun j hj => by
      obtain ⟨r, hr⟩ := hj
      exact ⟨r, (hatom j r i hr).symm⟩)
  have hmass : Tendsto (fun j => a i / normalizer j) atTop (nhds (a i)) := by
    convert (tendsto_const_nhds (x := a i)).div hnorm (by norm_num : (1 : ℝ) ≠ 0) using 1
    simp only [div_one]
  exact tendsto_nhds_unique hmass hchoice

end SingletonTransfer.Structure
