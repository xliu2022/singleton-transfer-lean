module

public import SingletonTransfer.Hypergraph.ProductLinkBounds
public import SingletonTransfer.Weighted.ChannelDeviation
public import SingletonTransfer.Weighted.FiniteEventSelection

/-!
# Completing actual anchored product sections to an edge

The anchor event is counted under the uniform injection law. The proved
channel tail estimate removes the two bad conditional-section events; the
remaining ordinary links are handled by their actual stationary kernels.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open InjectionChannel WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v

variable {ι : Type u} {V : ι → Type v} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {m : ℕ}

theorem exists_anchored_cross_edge (G : ∀ i, KGraph (m + 2) (V i))
    {r ε : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card (V i)))
    (hm : ∀ i, m < Fintype.card (V i))
    (herr : ∀ j ≤ m, ∀ i, error (Fin j) (V i) ≤ ε)
    (A : Fin m → Finset (∀ i, V i)) (B C : Finset (∀ i, V i))
    (hb : 0 < mass (piWeight (fun i => uniformWeight (V i))) B)
    (hc : 0 < mass (piWeight (fun i => uniformWeight (V i))) C)
    (hcross : 36 * r ^ 2 < mass (piWeight (fun i => uniformWeight (V i))) B *
      mass (piWeight (fun i => uniformWeight (V i))) C)
    (hbudget : (m : ℝ) * ε +
        4 * ε ^ 2 / mass (piWeight (fun i => uniformWeight (V i))) B +
        4 * ε ^ 2 / mass (piWeight (fun i => uniformWeight (V i))) C <
      ∏ j, mass (piWeight (fun i => uniformWeight (V i))) (A j)) :
    ∃ a : ∀ i, Fin m ↪ V i, (∀ j, point a j ∈ A j) ∧
      ∃ x y : ∀ i, remaining (a i),
        (fun i => (x i).val) ∈ B ∧ (fun i => (y i).val) ∈ C ∧
          ∀ i, (G i).anchoredLink (a i) (x i) (y i) := by
  classical
  let instVertex (i : ι) : Nonempty (V i) :=
    Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hm i))
  let instAnchor (i : ι) : Nonempty (Fin m ↪ V i) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (hm i).le)
  let μ := piWeight (fun i => uniformWeight (V i))
  let ν := piWeight (fun i => uniformWeight (Fin m ↪ V i))
  let K := WeightedChannel.piKernel (fun i => InjectionChannel.kernel (J := Fin m) (X := V i))
  let b := mass μ B
  let c := mass μ C
  let E := anchorEvent A
  let badB := Finset.univ.filter (fun a => WeightedChannel.apply μ K (indicator B) a < b / 2)
  let badC := Finset.univ.filter (fun a => WeightedChannel.apply μ K (indicator C) a < c / 2)
  have hμ : Palette.IsProbabilityWeight μ := isProbabilityWeight_pi
    (fun _ => isProbabilityWeight_uniformWeight)
  have hν : Palette.IsProbabilityWeight ν := isProbabilityWeight_pi
    (fun _ => isProbabilityWeight_uniformWeight)
  have hstat := WeightedChannel.Stationary.pi (fun i =>
    stationary (J := Fin m) (X := V i) (by simpa using hm i))
  have hbound := meanZeroBound_pi (A := fun _ : ι => Fin m)
    (fun i => by simpa using hm i) (herr m le_rfl)
  have hlowB : mass ν badB ≤ 4 * ε ^ 2 / b := by
    have h := hbound.lower_tail_mass_le hμ hν.1 hstat (indicator B)
      (fun x => by by_cases hx : x ∈ B <;> simp [indicator, hx])
      (fun x => by by_cases hx : x ∈ B <;> simp [indicator, hx])
      (by simpa only [mean_indicator] using hb)
    simpa only [mean_indicator] using h
  have hlowC : mass ν badC ≤ 4 * ε ^ 2 / c := by
    have h := hbound.lower_tail_mass_le hμ hν.1 hstat (indicator C)
      (fun x => by by_cases hx : x ∈ C <;> simp [indicator, hx])
      (fun x => by by_cases hx : x ∈ C <;> simp [indicator, hx])
      (by simpa only [mean_indicator] using hc)
    simpa only [mean_indicator] using h
  have hE := anchorEvent_mass_lower hε (fun i => (hm i).le)
    (fun j hj => herr j hj.le) A
  have hgood : mass ν badB + mass ν badC < mass ν E := by
    change (∏ j, mass μ (A j)) - (m : ℝ) * ε ≤ mass ν E at hE
    change (m : ℝ) * ε + 4 * ε ^ 2 / b + 4 * ε ^ 2 / c < ∏ j, mass μ (A j) at hbudget
    linarith
  obtain ⟨a, ha, haB, haC⟩ := exists_mem_outside_two_of_mass hν.1 E badB badC hgood
  have hBhalf : b / 2 ≤ mass (piWeight (fun i => uniformWeight (remaining (a i))))
      (puncturedSection B a) := by
    rw [← channel_indicator_eq_punctured_mass hm]
    exact le_of_not_gt (fun h => haB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hChalf : c / 2 ≤ mass (piWeight (fun i => uniformWeight (remaining (a i))))
      (puncturedSection C a) := by
    rw [← channel_indicator_eq_punctured_mass hm]
    exact le_of_not_gt (fun h => haC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hp : ∃ x ∈ puncturedSection B a, ∃ y ∈ puncturedSection C a,
      ∀ i, (G i).anchoredLink (a i) (x i) (y i) := by
    by_contra hn
    push Not at hn
    have hlink := productLink_cross_mass_le G hr hr3 hG hm a
      (puncturedSection B a) (puncturedSection C a) (by
        intro x hx y hy hall
        obtain ⟨i, hi⟩ := hn x hx y hy
        exact hi (hall i))
    have hposB : 0 ≤ mass (piWeight (fun i => uniformWeight (remaining (a i))))
        (puncturedSection B a) := le_trans (by exact (div_pos hb (by norm_num)).le) hBhalf
    have hmul := mul_le_mul hBhalf hChalf (by exact (div_pos hc (by norm_num)).le) hposB
    change 36 * r ^ 2 < b * c at hcross
    nlinarith only [hlink, hmul, hcross]
  obtain ⟨x, hx, y, hy, hxy⟩ := hp
  exact ⟨a, (mem_anchorEvent A a).1 ha, x, y,
    (mem_puncturedSection B a x).1 hx, (mem_puncturedSection C a y).1 hy, hxy⟩

variable [Nonempty ι]

/-- The preceding selected vertices form an actual ordered edge of the
categorical product, with both completion vertices and every anchor in its
prescribed set. -/
theorem anchored_tuple_of_cross_edge (G : ∀ i, KGraph (m + 2) (V i))
    (A : Fin m → Finset (∀ i, V i)) (B C : Finset (∀ i, V i))
    (a : ∀ i, Fin m ↪ V i) (ha : ∀ j, point a j ∈ A j)
    (x y : ∀ i, remaining (a i))
    (hx : (fun i => (x i).val) ∈ B) (hy : (fun i => (y i).val) ∈ C)
    (hxy : ∀ i, (G i).anchoredLink (a i) (x i) (y i)) :
    ∃ t : Fin (m + 2) → ∀ i, V i, tupleEdge t ∈ (pi G).edges ∧
      t 0 ∈ B ∧ t 1 ∈ C ∧ ∀ j : Fin m, t j.succ.succ ∈ A j := by
  refine ⟨anchoredCompletion a x y, (anchoredCompletion_edge_iff G a x y).2 hxy, ?_, ?_, ?_⟩
  · exact hx
  · exact hy
  · exact ha

end SingletonTransfer.KGraph
