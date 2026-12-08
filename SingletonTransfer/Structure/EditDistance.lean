module

public import SingletonTransfer.Hypergraph.Relabel
public import SingletonTransfer.Hypergraph.EdgeDensity
public import SingletonTransfer.Regularity.RegularityEdits
public import Mathlib.Data.Nat.Find

/-!
# Edit distance of finite uniform hypergraphs

The labelled discrepancy is the actual number of unordered edges in the
symmetric difference.  Minimising over all vertex permutations gives the
unlabelled edit count.  Its normalization is `k! / |V|^k`, as in the structure
transfer manuscript.  The minimum is attained; no choice of a distinguished
vertex ordering enters its value.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped symmDiff

attribute [local instance] Classical.propDecidable

universe u v w

variable {k : ℕ} {V : Type u} {W : Type v} {U : Type w}
  [DecidableEq V] [DecidableEq W] [DecidableEq U]

/-- The number of actual unordered edge edits with the vertices fixed. -/
def edgeDisagreement (G H : KGraph k V) : ℕ := (G.edges ∆ H.edges).card

@[simp] theorem edgeDisagreement_self (G : KGraph k V) :
    edgeDisagreement G G = 0 := by
  simp [edgeDisagreement]

theorem edgeDisagreement_comm (G H : KGraph k V) :
    edgeDisagreement G H = edgeDisagreement H G := by
  simp only [edgeDisagreement, symmDiff_comm]

theorem edgeDisagreement_triangle (G H K : KGraph k V) :
    edgeDisagreement G K ≤ edgeDisagreement G H + edgeDisagreement H K := by
  apply (Finset.card_le_card (show G.edges ∆ K.edges ⊆
    (G.edges ∆ H.edges) ∪ (H.edges ∆ K.edges) from ?_)).trans
    (Finset.card_union_le _ _)
  intro e he
  simp only [Finset.mem_symmDiff, Finset.mem_union] at *
  tauto

@[simp] theorem edgeDisagreement_eq_zero_iff (G H : KGraph k V) :
    edgeDisagreement G H = 0 ↔ G = H := by
  constructor
  · intro h
    have he : G.edges ∆ H.edges = ∅ := Finset.card_eq_zero.mp h
    apply KGraph.ext
    ext e
    have hn : e ∉ G.edges ∆ H.edges := by rw [he]; simp
    simp only [Finset.mem_symmDiff] at hn
    tauto
  · rintro rfl
    exact edgeDisagreement_self G

/-- Relabelling both graphs preserves their labelled discrepancy exactly. -/
theorem edgeDisagreement_relabel (G H : KGraph k V) (e : V ≃ W) :
    edgeDisagreement (G.relabel e) (H.relabel e) = edgeDisagreement G H := by
  symm
  apply Finset.card_bij (fun s _ => s.image e)
  · intro s hs
    simpa only [Finset.mem_symmDiff, mem_edges_relabel] using hs
  · intro s _ t _ hst
    exact Finset.image_injective e.injective hst
  · intro t ht
    let s := t.image e.symm
    have hst : s.image e = t := by
      simp [s, Finset.image_image]
    refine ⟨s, ?_, hst⟩
    rw [← hst] at ht
    simpa only [Finset.mem_symmDiff, mem_edges_relabel] using ht

@[simp] theorem relabel_refl_equiv (G : KGraph k V) :
    G.relabel (Equiv.refl V) = G := by
  apply KGraph.ext
  simp [relabel]

omit [DecidableEq V] in
theorem relabel_comp_equiv (G : KGraph k V) (e : V ≃ W) (f : W ≃ U) :
    (G.relabel e).relabel f = G.relabel (e.trans f) := by
  apply KGraph.ext
  simp only [relabel, Finset.image_image, Equiv.coe_trans, Function.comp_def]

@[simp] theorem relabel_inverse_equiv (G : KGraph k V) (e : V ≃ W) :
    (G.relabel e).relabel e.symm = G := by
  rw [relabel_comp_equiv]
  have h : e.trans e.symm = Equiv.refl V := by ext x; simp
  rw [h, relabel_refl_equiv]

theorem exists_relabel_disagreement (G H : KGraph k V) :
    ∃ n : ℕ, ∃ e : Equiv.Perm V, edgeDisagreement G (H.relabel e) = n :=
  ⟨edgeDisagreement G (H.relabel (Equiv.refl V)), Equiv.refl V, rfl⟩

/-- The least possible number of edits over all vertex bijections.
The `Nat.find` definition records an attained minimum, even before finiteness
of the ambient vertex type is used for the normalization. -/
def editCount (G H : KGraph k V) : ℕ :=
  Nat.find (exists_relabel_disagreement G H)

theorem exists_optimal_editCount (G H : KGraph k V) :
    ∃ e : Equiv.Perm V, edgeDisagreement G (H.relabel e) = editCount G H :=
  Nat.find_spec (exists_relabel_disagreement G H)

theorem editCount_le (G H : KGraph k V) (e : Equiv.Perm V) :
    editCount G H ≤ edgeDisagreement G (H.relabel e) :=
  Nat.find_min' (exists_relabel_disagreement G H) ⟨e, rfl⟩

theorem editCount_le_edgeDisagreement (G H : KGraph k V) :
    editCount G H ≤ edgeDisagreement G H := by
  simpa only [relabel_refl_equiv] using editCount_le G H (Equiv.refl V)

@[simp] theorem editCount_self (G : KGraph k V) : editCount G G = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using editCount_le_edgeDisagreement G G)

private theorem editCount_symm_le (G H : KGraph k V) :
    editCount H G ≤ editCount G H := by
  obtain ⟨e, he⟩ := exists_optimal_editCount G H
  calc
    editCount H G ≤ edgeDisagreement H (G.relabel e.symm) := editCount_le _ _ _
    _ = edgeDisagreement (H.relabel e) ((G.relabel e.symm).relabel e) :=
      (edgeDisagreement_relabel _ _ e).symm
    _ = edgeDisagreement (H.relabel e) G := by
      rw [show (G.relabel e.symm).relabel e = G from relabel_inverse_equiv G e.symm]
    _ = edgeDisagreement G (H.relabel e) := edgeDisagreement_comm _ _
    _ = editCount G H := he

theorem editCount_comm (G H : KGraph k V) : editCount G H = editCount H G :=
  le_antisymm (editCount_symm_le H G) (editCount_symm_le G H)

theorem editCount_triangle (G H K : KGraph k V) :
    editCount G K ≤ editCount G H + editCount H K := by
  obtain ⟨e, he⟩ := exists_optimal_editCount G H
  obtain ⟨f, hf⟩ := exists_optimal_editCount H K
  calc
    editCount G K ≤ edgeDisagreement G (K.relabel (f.trans e)) := editCount_le _ _ _
    _ = edgeDisagreement G ((K.relabel f).relabel e) := by rw [relabel_comp_equiv]
    _ ≤ edgeDisagreement G (H.relabel e) +
        edgeDisagreement (H.relabel e) ((K.relabel f).relabel e) :=
      edgeDisagreement_triangle _ _ _
    _ = editCount G H + editCount H K := by
      rw [edgeDisagreement_relabel, he, hf]

theorem editCount_relabel_right (G H : KGraph k V) (e : Equiv.Perm V) :
    editCount G (H.relabel e) = editCount G H := by
  apply le_antisymm
  · obtain ⟨f, hf⟩ := exists_optimal_editCount G H
    have ht : e.trans (e.symm.trans f) = f := by ext x; simp
    have h := editCount_le G (H.relabel e) (e.symm.trans f)
    simpa only [relabel_comp_equiv, ht, hf] using h
  · obtain ⟨f, hf⟩ := exists_optimal_editCount G (H.relabel e)
    have h := editCount_le G H (e.trans f)
    rw [← relabel_comp_equiv, hf] at h
    exact h

theorem editCount_relabel_left (G H : KGraph k V) (e : Equiv.Perm V) :
    editCount (G.relabel e) H = editCount G H := by
  rw [editCount_comm, editCount_relabel_right, editCount_comm]

theorem editCount_eq_zero_iff (G H : KGraph k V) :
    editCount G H = 0 ↔ ∃ e : Equiv.Perm V, H.relabel e = G := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_optimal_editCount G H
    exact ⟨e, ((edgeDisagreement_eq_zero_iff _ _).mp (he.trans h)).symm⟩
  · rintro ⟨e, he⟩
    apply Nat.eq_zero_of_le_zero
    simpa only [he, edgeDisagreement_self] using editCount_le G H e

section Normalization

variable [Fintype V]

/-- The manuscript normalization of a single unordered edge edit. -/
def editScale (k : ℕ) (V : Type u) [Fintype V] : ℝ :=
  (k.factorial : ℝ) / (Fintype.card V : ℝ) ^ k

omit [DecidableEq V] in
theorem editScale_nonneg : 0 ≤ editScale k V := by
  unfold editScale
  positivity

omit [DecidableEq V] in
theorem editScale_pos [Nonempty V] : 0 < editScale k V := by
  unfold editScale
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) k)

/-- Normalized edits when the vertex labels are fixed. -/
def labeledEditDistance (G H : KGraph k V) : ℝ :=
  editScale k V * edgeDisagreement G H

/-- Normalized edit distance minimized over all vertex permutations. -/
def editDistance (G H : KGraph k V) : ℝ :=
  editScale k V * editCount G H

theorem editDistance_nonneg (G H : KGraph k V) : 0 ≤ editDistance G H :=
  mul_nonneg editScale_nonneg (Nat.cast_nonneg _)

theorem editDistance_le_labeled (G H : KGraph k V) :
    editDistance G H ≤ labeledEditDistance G H := by
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast editCount_le_edgeDisagreement G H)
    editScale_nonneg

theorem exists_optimal_editDistance (G H : KGraph k V) :
    ∃ e : Equiv.Perm V, labeledEditDistance G (H.relabel e) = editDistance G H := by
  obtain ⟨e, he⟩ := exists_optimal_editCount G H
  exact ⟨e, by simp only [labeledEditDistance, editDistance, he]⟩

theorem editDistance_le (G H : KGraph k V) (e : Equiv.Perm V) :
    editDistance G H ≤ labeledEditDistance G (H.relabel e) :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast editCount_le G H e) editScale_nonneg

@[simp] theorem editDistance_self (G : KGraph k V) : editDistance G G = 0 := by
  simp [editDistance]

theorem editDistance_comm (G H : KGraph k V) : editDistance G H = editDistance H G := by
  simp only [editDistance, editCount_comm]

theorem editDistance_triangle (G H K : KGraph k V) :
    editDistance G K ≤ editDistance G H + editDistance H K := by
  have h : (editCount G K : ℝ) ≤ editCount G H + editCount H K := by
    exact_mod_cast editCount_triangle G H K
  simpa only [editDistance, mul_add] using
    mul_le_mul_of_nonneg_left h (editScale_nonneg (k := k) (V := V))

theorem editDistance_relabel_right (G H : KGraph k V) (e : Equiv.Perm V) :
    editDistance G (H.relabel e) = editDistance G H := by
  simp only [editDistance, editCount_relabel_right]

theorem editDistance_relabel_left (G H : KGraph k V) (e : Equiv.Perm V) :
    editDistance (G.relabel e) H = editDistance G H := by
  simp only [editDistance, editCount_relabel_left]

theorem editDistance_eq_zero_iff [Nonempty V] (G H : KGraph k V) :
    editDistance G H = 0 ↔ ∃ e : Equiv.Perm V, H.relabel e = G := by
  rw [editDistance, mul_eq_zero]
  simp only [ne_of_gt (editScale_pos (k := k) (V := V)), false_or, Nat.cast_eq_zero,
    editCount_eq_zero_iff]

/-- The edge homomorphism density changes by at most the labelled edit cost. -/
theorem abs_uniformValue_sub_le_labeled (G H : KGraph k V) :
    |G.uniformValue - H.uniformValue| ≤ labeledEditDistance G H := by
  have heq (K : KGraph k V) : K.uniformValue = editScale k V * K.edges.card := by
    rw [uniformValue_eq, editScale]
    ring
  rw [heq, heq, ← mul_sub, abs_mul, abs_of_nonneg editScale_nonneg]
  exact mul_le_mul_of_nonneg_left
    (SingletonTransfer.Regularity.abs_card_sub_card_le_symmDiff G.edges H.edges)
    editScale_nonneg

@[simp] theorem uniformValue_relabel_perm (G : KGraph k V) (e : Equiv.Perm V) :
    (G.relabel e).uniformValue = G.uniformValue := by
  simp only [uniformValue_eq, card_edges_relabel]

/-- The edge homomorphism density is 1-Lipschitz in normalized edit distance. -/
theorem abs_uniformValue_sub_le_editDistance (G H : KGraph k V) :
    |G.uniformValue - H.uniformValue| ≤ editDistance G H := by
  obtain ⟨e, he⟩ := exists_optimal_editDistance G H
  have h := abs_uniformValue_sub_le_labeled G (H.relabel e)
  simpa only [uniformValue_relabel_perm, he] using h

end Normalization
end SingletonTransfer.KGraph
