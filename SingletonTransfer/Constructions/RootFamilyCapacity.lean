module

public import SingletonTransfer.Constructions.RootCapacity
public import SingletonTransfer.Constructions.OrdinaryRoot
public import Mathlib.Topology.Order.Monotone

/-!
# Root capacity of an indexed family

The family may have arbitrarily many palettes and different finite color types.
Continuity of Φ passes from individual Lagrangians to their supremum. The simple
ordinary constructions have the same supremum by the data-cloning estimate.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v
variable {k : ℕ} {ι : Type u} {V : ι → Type v} [∀ i, Fintype (V i)]

/-- The supremum of the Lagrangians in an indexed palette family. -/
noncomputable def familyCapacity (P : ∀ i, Palette k (V i)) : ℝ :=
  sSup (Set.range fun i => lagrangian (P i))

theorem familyCapacity_bddAbove (P : ∀ i, Palette k (V i)) :
    BddAbove (Set.range fun i => lagrangian (P i)) := by
  refine ⟨1, ?_⟩
  rintro a ⟨i, rfl⟩
  exact lagrangian_le_one (P i)

theorem lagrangian_le_familyCapacity (P : ∀ i, Palette k (V i)) (i : ι) :
    lagrangian (P i) ≤ familyCapacity P :=
  le_csSup (familyCapacity_bddAbove P) (Set.mem_range_self i)

section Nonempty
variable [Nonempty ι]

theorem familyCapacity_nonneg (P : ∀ i, Palette k (V i)) : 0 ≤ familyCapacity P := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (lagrangian_nonneg (P i)).trans (lagrangian_le_familyCapacity P i)

theorem familyCapacity_le_one (P : ∀ i, Palette k (V i)) : familyCapacity P ≤ 1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro a ⟨i, rfl⟩
  exact lagrangian_le_one (P i)

variable [∀ i, Nonempty (V i)]

/-- Taking the supremum over an arbitrary nonempty data family commutes with
 the root-capacity transformation. -/
theorem familyCapacity_rootExtension_eq_phi (P : ∀ i, Palette k (V i)) (q : ℕ)
    (hq : 0 < q) (hk : 0 < k) :
    familyCapacity (fun i => (P i).rootExtension q) = phi q k (familyCapacity P) := by
  have hmap := Monotone.map_csSup_of_continuousAt
    (continuous_phi q k).continuousAt (phi_mono q k)
    (Set.range_nonempty (fun i => lagrangian (P i))) (familyCapacity_bddAbove P)
  have hset : Set.range (fun i => lagrangian ((P i).rootExtension q)) =
      phi q k '' Set.range (fun i => lagrangian (P i)) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨lagrangian (P i), Set.mem_range_self i,
        (lagrangian_rootExtension_eq_phi (P i) q hq hk).symm⟩
    · rintro ⟨b, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, lagrangian_rootExtension_eq_phi (P i) q hq hk⟩
  change sSup _ = phi q k (sSup _)
  rw [hset]
  exact hmap.symm

/-- Values of the actual simple root extensions after positive data blowups. -/
def ordinaryRootFamilyValues (P : ∀ i, Palette k (V i)) (q : ℕ) : Set ℝ :=
  {a | ∃ i L, 0 < L ∧ lagrangian (((P i).blowup L).simpleRootExtension q) = a}

/-- The ordinary family capacity uses only simple tuples, with the roots fixed. -/
noncomputable def ordinaryRootFamilyCapacity (P : ∀ i, Palette k (V i)) (q : ℕ) : ℝ :=
  sSup (ordinaryRootFamilyValues P q)

omit [∀ i, Nonempty (V i)] in
theorem ordinaryRootFamilyValues_nonempty (P : ∀ i, Palette k (V i)) (q : ℕ) :
    (ordinaryRootFamilyValues P q).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨_, i, 1, Nat.zero_lt_one, rfl⟩

omit [Nonempty ι] [∀ i, Nonempty (V i)] in
theorem ordinaryRootFamilyValues_bddAbove (P : ∀ i, Palette k (V i)) (q : ℕ) :
    BddAbove (ordinaryRootFamilyValues P q) := by
  refine ⟨1, ?_⟩
  rintro a ⟨i, L, hL, rfl⟩
  exact lagrangian_le_one _

omit [Nonempty ι] [∀ i, Nonempty (V i)] in
theorem lagrangian_simpleRootExtension_blowup_le_familyCapacity
    (P : ∀ i, Palette k (V i)) (q : ℕ) (i : ι) {L : ℕ} (hL : 0 < L) :
    lagrangian (((P i).blowup L).simpleRootExtension q) ≤ ordinaryRootFamilyCapacity P q :=
  le_csSup (ordinaryRootFamilyValues_bddAbove P q) ⟨i, L, hL, rfl⟩

/-- The supremum over simple root extensions equals the supremum over full
 extensions; the proof uses actual blowups of every member of the family. -/
theorem ordinaryRootFamilyCapacity_eq_rootFamilyCapacity
    (P : ∀ i, Palette k (V i)) (q : ℕ) :
    ordinaryRootFamilyCapacity P q = familyCapacity (fun i => (P i).rootExtension q) := by
  apply le_antisymm
  · apply csSup_le (ordinaryRootFamilyValues_nonempty P q)
    rintro a ⟨i, L, hL, rfl⟩
    exact (lagrangian_simpleRootExtension_blowup_le (P i)).trans
      (lagrangian_le_familyCapacity (fun i => (P i).rootExtension q) i)
  · apply csSup_le (Set.range_nonempty _)
    rintro a ⟨i, rfl⟩
    by_contra h
    have hgap : 0 < lagrangian ((P i).rootExtension q) - ordinaryRootFamilyCapacity P q :=
      sub_pos.mpr (lt_of_not_ge h)
    obtain ⟨L, hL, happ, _⟩ := exists_simpleRootExtension_blowup_approx (P i) q hgap
    have hu := lagrangian_simpleRootExtension_blowup_le_familyCapacity P q i hL
    have he : lagrangian ((P i).rootExtension q) -
        (lagrangian ((P i).rootExtension q) - ordinaryRootFamilyCapacity P q) =
          ordinaryRootFamilyCapacity P q := by ring
    rw [he] at happ
    exact (not_lt_of_ge hu) happ

/-- The ordinary capacity is exactly Φ of the supremum of the data Lagrangians. -/
theorem ordinaryRootFamilyCapacity_eq_phi (P : ∀ i, Palette k (V i)) (q : ℕ)
    (hq : 0 < q) (hk : 0 < k) :
    ordinaryRootFamilyCapacity P q = phi q k (familyCapacity P) := by
  rw [ordinaryRootFamilyCapacity_eq_rootFamilyCapacity,
    familyCapacity_rootExtension_eq_phi P q hq hk]

end Nonempty
end SingletonTransfer.Palette
