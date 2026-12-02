module

public import SingletonTransfer.Cherry.OrderedReservoir
public import SingletonTransfer.Hypergraph.OrderedPairNaturality

/-! Actual reservoir blocks stay in the required three gaps of every target pair. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.OrderedReservoir

attribute [local instance] Classical.propDecidable
variable {h M : ℕ}

def sourceGap (p : Face 2 (Fin h)) (i : Fin h) : Fin 3 :=
  if i < p.lower then 0 else if i < p.upper then 1 else 2

theorem sourceGap_eq_of_inGap (p : Face 2 (Fin h)) (i : Fin h) (g : Fin 3)
    (hi : p.InGap g i) : sourceGap p i = g := by
  fin_cases g
  · simp only [sourceGap, (p.inGap_zero_iff i).mp hi, ite_true]
    rfl
  · obtain ⟨hl,hu⟩ := (p.inGap_one_iff i).mp hi
    simp only [sourceGap, not_lt_of_ge hl.le, ite_false, hu, ite_true]
    rfl
  · have hu := (p.inGap_two_iff i).mp hi
    simp only [sourceGap, not_lt_of_ge (p.lower_lt_upper.trans hu).le,
      not_lt_of_ge hu.le, ite_false]
    rfl

theorem inGap_sourceGap (p : Face 2 (Fin h)) (i : Fin h) (hi : i ∉ p.val) :
    p.InGap (sourceGap p i) i := by
  have hil : i ≠ p.lower := fun he => hi ((p.mem_pair_iff i).mpr (Or.inl he))
  have hiu : i ≠ p.upper := fun he => hi ((p.mem_pair_iff i).mpr (Or.inr he))
  unfold sourceGap
  split_ifs with hl hu
  · exact (p.inGap_zero_iff i).mpr hl
  · exact (p.inGap_one_iff i).mpr
      ⟨lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hil), hu⟩
  · exact (p.inGap_two_iff i).mpr (lt_of_le_of_ne (le_of_not_gt hu) (Ne.symm hiu))

def referenceGap (p : Face 2 (Fin h)) (g : Fin 3) : Fin (h+1) :=
  if g = 0 then 0 else if g = 1 then ⟨p.lower.val+1, by omega⟩ else Fin.last h

theorem block_in_sourceGap (p : Face 2 (Fin h)) (i : Fin h) (hi : i ∉ p.val) (u : Fin M) :
    (Face.map (target h M).toEmbedding p).InGap (sourceGap p i) (block M i.castSucc u) := by
  have hs := inGap_sourceGap p i hi
  generalize hg : sourceGap p i = g at hs ⊢
  fin_cases g
  · apply (Face.inGap_zero_iff _ _).mpr
    rw [Face.lower_map]
    exact block_lt_target i.castSucc p.lower ((p.inGap_zero_iff i).mp hs).le u
  · apply (Face.inGap_one_iff _ _).mpr
    rw [Face.lower_map, Face.upper_map]
    obtain ⟨hl,hu⟩ := (p.inGap_one_iff i).mp hs
    exact ⟨target_lt_block p.lower i.castSucc hl u, block_lt_target i.castSucc p.upper hu.le u⟩
  · apply (Face.inGap_two_iff _ _).mpr
    rw [Face.upper_map]
    exact target_lt_block p.upper i.castSucc ((p.inGap_two_iff i).mp hs) u

theorem reference_block_inGap (p : Face 2 (Fin h)) (g : Fin 3) (u : Fin M) :
    (Face.map (target h M).toEmbedding p).InGap g (block M (referenceGap p g) u) := by
  fin_cases g
  · apply (Face.inGap_zero_iff _ _).mpr
    rw [Face.lower_map]
    apply block_lt_target
    exact Nat.zero_le _
  · apply (Face.inGap_one_iff _ _).mpr
    rw [Face.lower_map, Face.upper_map]
    constructor
    · apply target_lt_block
      exact Nat.lt_succ_self _
    · apply block_lt_target
      exact p.lower_lt_upper
  · apply (Face.inGap_two_iff _ _).mpr
    rw [Face.upper_map]
    apply target_lt_block
    exact p.upper.isLt

end SingletonTransfer.Cherry.OrderedReservoir
