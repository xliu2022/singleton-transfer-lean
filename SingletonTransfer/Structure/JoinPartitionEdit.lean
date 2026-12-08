module

public import SingletonTransfer.Structure.Join
public import SingletonTransfer.Structure.EditRestriction

/-!
# Finite edit cost of changing a join partition

Changing the data/root label of vertices in `A` can change only edges
meeting `A`.  The normalized cost is at most `r*|A|/N`.  This statement
uses actual finite joins on the same ambient vertex set.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped symmDiff
attribute [local instance] Classical.propDecidable

universe u v
variable {k : ℕ} {V : Type u} {I : Type v} [Fintype V] [DecidableEq V]

def partitionJoin (label : V → Option I) (B : KGraph k V) : KGraph k V where
  edges := B.edges.filter (fun e => ∀ x ∈ e, label x = none) ∪
    (Finset.univ.powersetCard k).filter (RootAdmissible label)
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact B.uniform e (Finset.mem_filter.mp he).1
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

theorem mem_partitionJoin (label : V → Option I) (B : KGraph k V) (e : Finset V) :
    e ∈ (partitionJoin label B).edges ↔
      (e ∈ B.edges ∧ ∀ x ∈ e, label x = none) ∨
        (e.card = k ∧ RootAdmissible label e) := by
  simp [partitionJoin]

omit [Fintype V] [DecidableEq V] in
theorem rootAdmissible_congr_on (label label' : V → Option I) (e : Finset V)
    (h : ∀ x ∈ e, label x = label' x) :
    RootAdmissible label e ↔ RootAdmissible label' e := by
  unfold RootAdmissible
  constructor
  · rintro ⟨⟨x, hx, hn⟩, hd⟩
    refine ⟨⟨x, hx, by rwa [← h x hx]⟩, ?_⟩
    intro x hx y hy he hn
    exact hd x hx y hy (by simpa only [h x hx, h y hy] using he)
      (by simpa only [h x hx] using hn)
  · rintro ⟨⟨x, hx, hn⟩, hd⟩
    refine ⟨⟨x, hx, by rwa [h x hx]⟩, ?_⟩
    intro x hx y hy he hn
    exact hd x hx y hy (by simpa only [← h x hx, ← h y hy] using he)
      (by simpa only [← h x hx] using hn)

theorem edgeDisagreement_partitionJoin_fixed_le (label : V → Option I) (B C : KGraph k V) :
    edgeDisagreement (partitionJoin label B) (partitionJoin label C) ≤ edgeDisagreement B C := by
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_symmDiff, mem_partitionJoin] at he ⊢
  tauto

theorem edgeDisagreement_partitionJoin_labels_le (label label' : V → Option I)
    (B : KGraph k V) (A : Finset V) (hlabel : ∀ x, x ∉ A → label x = label' x)
    (hk : 0 < k) :
    edgeDisagreement (partitionJoin label B) (partitionJoin label' B) ≤
      A.card * (Fintype.card V - 1).choose (k - 1) := by
  apply (Finset.card_le_card (show
    (partitionJoin label B).edges ∆ (partitionJoin label' B).edges ⊆ incidentSets k A from ?_)).trans
    (card_incidentSets_le A hk)
  intro e he
  have hc : e.card = k := by
    rcases Finset.mem_symmDiff.mp he with ⟨he, _⟩ | ⟨he, _⟩
    · exact (partitionJoin label B).uniform e he
    · exact (partitionJoin label' B).uniform e he
  apply (mem_incidentSets A e).mpr
  refine ⟨hc, ?_⟩
  by_contra! hnot
  have hl : ∀ x ∈ e, label x = label' x := fun x hx => hlabel x (hnot x hx)
  have hd : (∀ x ∈ e, label x = none) ↔ ∀ x ∈ e, label' x = none := by
    constructor <;> intro h x hx
    · simpa only [← hl x hx] using h x hx
    · simpa only [hl x hx] using h x hx
  have heq : e ∈ (partitionJoin label B).edges ↔ e ∈ (partitionJoin label' B).edges := by
    rw [mem_partitionJoin, mem_partitionJoin, hd, rootAdmissible_congr_on label label' e hl]
  rcases Finset.mem_symmDiff.mp he with ⟨h, hn⟩ | ⟨h, hn⟩
  · exact hn (heq.mp h)
  · exact hn (heq.mpr h)

theorem labeledEditDistance_partitionJoin_le [Nonempty V]
    (label label' : V → Option I) (B C : KGraph k V) (A : Finset V)
    (hlabel : ∀ x, x ∉ A → label x = label' x) (hk : 0 < k) :
    labeledEditDistance (partitionJoin label B) (partitionJoin label' C) ≤
      labeledEditDistance B C + (k : ℝ) / Fintype.card V * A.card := by
  have hraw := (edgeDisagreement_triangle (partitionJoin label B) (partitionJoin label C)
    (partitionJoin label' C)).trans
    (Nat.add_le_add (edgeDisagreement_partitionJoin_fixed_le label B C)
      (edgeDisagreement_partitionJoin_labels_le label label' C A hlabel hk))
  have hrawR : (edgeDisagreement (partitionJoin label B) (partitionJoin label' C) : ℝ) ≤
      edgeDisagreement B C + (A.card : ℝ) * (Fintype.card V - 1).choose (k - 1) := by
    exact_mod_cast hraw
  calc
    _ ≤ editScale k V * (edgeDisagreement B C +
        (A.card : ℝ) * (Fintype.card V - 1).choose (k - 1)) :=
      mul_le_mul_of_nonneg_left hrawR editScale_nonneg
    _ = labeledEditDistance B C +
        (editScale k V * (Fintype.card V - 1).choose (k - 1)) * A.card := by
      unfold labeledEditDistance
      ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (editScale_mul_choose_le (U := V) hk) (Nat.cast_nonneg _))

end SingletonTransfer.KGraph
