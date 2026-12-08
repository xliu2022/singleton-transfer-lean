module

public import SingletonTransfer.Structure.CleanupEdit

/-! Small cleanups preserve both vanishing and positive separation in edit distance. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Filter
open scoped Topology

variable {k : ℕ}

theorem abs_editDistance_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (G H G' H' : KGraph k V) :
    |editDistance G H - editDistance G' H'| ≤ editDistance G G' + editDistance H H' := by
  have h₁ := editDistance_triangle G G' H
  have h₂ := editDistance_triangle G' H' H
  have h₃ := editDistance_triangle G' G H'
  have h₄ := editDistance_triangle G H H'
  rw [editDistance_comm H' H] at h₂
  rw [editDistance_comm G' G] at h₃
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem tendsto_editDistance_sub_of_small_edits
    {n : ℕ → ℕ} (G H G' H' : (j : ℕ) → KGraph k (Fin (n j)))
    (hG : Tendsto (fun j => editDistance (G j) (G' j)) atTop (nhds 0))
    (hH : Tendsto (fun j => editDistance (H j) (H' j)) atTop (nhds 0)) :
    Tendsto (fun j => editDistance (G j) (H j) - editDistance (G' j) (H' j))
      atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun j => abs_nonneg _)
    (fun j => abs_editDistance_sub_le (G j) (H j) (G' j) (H' j))
    (by simpa only [zero_add] using hG.add hH)

theorem tendsto_editDistance_iff_of_small_edits
    {n : ℕ → ℕ} (G H G' H' : (j : ℕ) → KGraph k (Fin (n j)))
    (hG : Tendsto (fun j => editDistance (G j) (G' j)) atTop (nhds 0))
    (hH : Tendsto (fun j => editDistance (H j) (H' j)) atTop (nhds 0)) :
    Tendsto (fun j => editDistance (G j) (H j)) atTop (nhds 0) ↔
      Tendsto (fun j => editDistance (G' j) (H' j)) atTop (nhds 0) := by
  have hd := tendsto_editDistance_sub_of_small_edits G H G' H' hG hH
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub hd
  · intro h
    simpa only [sub_add_cancel, add_zero] using hd.add h

theorem eventually_lower_editDistance_of_small_edits
    {n : ℕ → ℕ} (G H G' H' : (j : ℕ) → KGraph k (Fin (n j)))
    (hG : Tendsto (fun j => editDistance (G j) (G' j)) atTop (nhds 0))
    (hH : Tendsto (fun j => editDistance (H j) (H' j)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) (hsep : ∀ᶠ j in atTop, ε ≤ editDistance (G j) (H j)) :
    ∀ᶠ j in atTop, ε / 2 ≤ editDistance (G' j) (H' j) := by
  have hd := tendsto_editDistance_sub_of_small_edits G H G' H' hG hH
  have he := hd.eventually (eventually_lt_nhds (half_pos hε))
  filter_upwards [hsep, he] with j hj he
  linarith

universe u v
variable {ι : Type u} {C : ι → Type v}
  [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem tendsto_editDistance_homFreeCore_iff
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k) (hF : ∀ i, (F i).edges.Nonempty)
    {n : ℕ → ℕ} (G H : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : Tendsto n atTop atTop) (hG : ∀ j, FreeFamily F (G j))
    (hH : ∀ j, FreeFamily F (H j)) :
    Tendsto (fun j => editDistance (homFreeCore F hF (G j)) (homFreeCore F hF (H j)))
        atTop (nhds 0) ↔
      Tendsto (fun j => editDistance (G j) (H j)) atTop (nhds 0) :=
  (tendsto_editDistance_iff_of_small_edits G H _ _
    (tendsto_editDistance_homFreeCore F hk hF n G hn hG)
    (tendsto_editDistance_homFreeCore F hk hF n H hn hH)).symm

end SingletonTransfer.KGraph
