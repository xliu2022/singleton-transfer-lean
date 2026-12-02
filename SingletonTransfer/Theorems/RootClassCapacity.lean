module

public import SingletonTransfer.Palette.ClassCapacity
public import SingletonTransfer.Constructions.RootClassRepresentation
public import SingletonTransfer.Constructions.OrdinaryRoot
public import Mathlib.Topology.Order.Monotone

/-!
# Capacity of the literal root-deletion class

The general palette and ordinary hypergraph classes have separate data
capacities. Each is transformed by Φ after allowing at most q distinguished
roots. The proof covers all finite hosts, including empty deleted data parts.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w
variable {k q : ℕ} {ι : Type u} {W : ι → Type v} {V : Type w}

theorem RootClass.finiteModel [Fintype V] [DecidableEq V]
    {A : ∀ i, Palette k (W i)} {P : Palette k V} (hP : RootClass A q P) :
    RootClass A q P.finiteModel.palette :=
  (rootClass_image_equiv_iff P (Fintype.equivFin V)).mpr hP

/-- Supremum over the complete class defined by deleting at most q roots. -/
noncomputable def rootClassCapacity (A : ∀ i, Palette k (W i)) (q : ℕ) : ℝ :=
  FinitePalette.capacity (fun P => RootClass A q P.palette)

/-- The same root-deletion capacity, restricted to symmetric rainbow palettes. -/
noncomputable def ordinaryRootClassCapacity (A : ∀ i, Palette k (W i)) (q : ℕ) : ℝ :=
  FinitePalette.capacity (fun P => RootClass A q P.palette ∧ P.palette.Rainbow ∧ P.palette.Symmetric)

theorem rootModels_nonempty (A : ∀ i, Palette k (W i)) (q : ℕ)
    (hA : ∀ i, (A i).tuples.Nonempty) : ∃ P : FinitePalette k, RootClass A q P.palette := by
  obtain ⟨P, hP⟩ := deficientModels_nonempty A hA
  exact ⟨P, hP.rootClass q⟩

theorem ordinaryRootModels_nonempty (A : ∀ i, Palette k (W i)) (q : ℕ)
    (hA : ∀ i, (A i).tuples.Nonempty) :
    ∃ P : FinitePalette k, RootClass A q P.palette ∧ P.palette.Rainbow ∧ P.palette.Symmetric := by
  obtain ⟨P, hP, hR, hS⟩ := ordinaryDeficientModels_nonempty A hA
  exact ⟨P, hP.rootClass q, hR, hS⟩

theorem lagrangian_le_rootClassCapacity [Fintype V] [DecidableEq V]
    {A : ∀ i, Palette k (W i)} {P : Palette k V} (hP : RootClass A q P) :
    lagrangian P ≤ rootClassCapacity A q := by
  have h := FinitePalette.le_capacity
    (C := fun F => RootClass A q F.palette) (P := P.finiteModel) hP.finiteModel
  simpa only [lagrangian_finiteModel, rootClassCapacity] using h

theorem lagrangian_le_ordinaryRootClassCapacity [Fintype V] [DecidableEq V]
    {A : ∀ i, Palette k (W i)} {P : Palette k V}
    (hP : RootClass A q P) (hR : P.Rainbow) (hS : P.Symmetric) :
    lagrangian P ≤ ordinaryRootClassCapacity A q := by
  have h := FinitePalette.le_capacity
    (C := fun F => RootClass A q F.palette ∧ F.palette.Rainbow ∧ F.palette.Symmetric)
    (P := P.finiteModel) ⟨hP.finiteModel, hR.finiteModel, hS.finiteModel⟩
  simpa only [lagrangian_finiteModel, ordinaryRootClassCapacity] using h

/-- The upper bound applies to every member of the literal class. -/
theorem rootClassCapacity_le_phi (A : ∀ i, Palette k (W i)) (q : ℕ)
    (hq : 0 < q) (hk : 0 < k) (hA : ∀ i, (A i).tuples.Nonempty) :
    rootClassCapacity A q ≤ phi q k (deficientCapacity A) := by
  apply FinitePalette.capacity_le (rootModels_nonempty A q hA)
  intro P hP
  exact hP.lagrangian_le_phi hq hk
    (fun _ hD => lagrangian_le_deficientCapacity hD)

/-- Padding the data by one isolated color allows the exact extension formula
to be used uniformly, even for an originally empty data palette. -/
theorem phi_lagrangian_le_rootClassCapacity [Fintype V] [DecidableEq V]
    (A : ∀ i, Palette k (W i)) (P : Palette k V) (q : ℕ)
    (hq : 0 < q) (hk : 0 < k) (hA : ∀ i, (A i).tuples.Nonempty)
    (hP : Deficient A P) : phi q k (lagrangian P) ≤ rootClassCapacity A q := by
  have hD : Deficient A P.addIsolated := (deficient_addIsolated_iff A P hk hA).mpr hP
  have h := lagrangian_le_rootClassCapacity (hD.rootExtension q)
  rw [lagrangian_rootExtension_eq_phi P.addIsolated q hq hk,
    lagrangian_addIsolated P hk] at h
  exact h

/-- The paper's root-capacity identity for the full palette class. -/
theorem rootClassCapacity_eq_phi (A : ∀ i, Palette k (W i)) (q : ℕ)
    (hq : 0 < q) (hk : 0 < k) (hA : ∀ i, (A i).tuples.Nonempty) :
    rootClassCapacity A q = phi q k (deficientCapacity A) := by
  apply le_antisymm (rootClassCapacity_le_phi A q hq hk hA)
  have hmap := Monotone.map_csSup_of_continuousAt
    (continuous_phi q k).continuousAt (phi_mono q k)
    (FinitePalette.values_nonempty (deficientModels_nonempty A hA))
    (FinitePalette.values_bddAbove (fun P => Deficient A P.palette))
  change phi q k (sSup (FinitePalette.values (fun P => Deficient A P.palette))) ≤ _
  rw [hmap]
  apply csSup_le ((FinitePalette.values_nonempty (deficientModels_nonempty A hA)).image _)
  rintro a ⟨b, ⟨P, hP, rfl⟩, rfl⟩
  exact phi_lagrangian_le_rootClassCapacity A P.palette q hq hk hA hP

/-- In the ordinary class, the deleted data is itself symmetric and rainbow. -/
theorem ordinaryRootClassCapacity_le_phi (A : ∀ i, Palette k (W i)) (q : ℕ)
    (hq : 0 < q) (hk : 0 < k) (hA : ∀ i, (A i).tuples.Nonempty) :
    ordinaryRootClassCapacity A q ≤ phi q k (ordinaryDeficientCapacity A) := by
  apply FinitePalette.capacity_le (ordinaryRootModels_nonempty A q hA)
  rintro P ⟨hP, hR, hS⟩
  exact hP.lagrangian_le_phi hq hk (fun R hD =>
    lagrangian_le_ordinaryDeficientCapacity hD (hR.induce Rᶜ) (hS.induce Rᶜ))

/-- Simple data blowups belong to the literal root class and approach the full
extension value, so the ordinary lower bound uses actual finite hypergraphs. -/
theorem phi_lagrangian_le_ordinaryRootClassCapacity [Fintype V] [DecidableEq V]
    (A : ∀ i, Palette k (W i)) (P : Palette k V) (q : ℕ)
    (hq : 0 < q) (hk : 0 < k) (hA : ∀ i, (A i).tuples.Nonempty)
    (hP : Deficient A P) (hS : P.Symmetric) :
    phi q k (lagrangian P) ≤ ordinaryRootClassCapacity A q := by
  have hD : Deficient A P.addIsolated := (deficient_addIsolated_iff A P hk hA).mpr hP
  have happrox (ε : ℝ) (hε : 0 < ε) :
      phi q k (lagrangian P) - ε < ordinaryRootClassCapacity A q := by
    obtain ⟨L, hL, hlo, _⟩ := exists_simpleRootExtension_blowup_approx P.addIsolated q hε
    have hclass := (hD.blowup L).simpleRootExtension q
    have hbound := lagrangian_le_ordinaryRootClassCapacity hclass
      (rainbow_simpleRootExtension _) (hS.addIsolated.blowup.simpleRootExtension)
    rw [lagrangian_rootExtension_eq_phi P.addIsolated q hq hk,
      lagrangian_addIsolated P hk] at hlo
    exact hlo.trans_le hbound
  by_contra h
  have hε : 0 < phi q k (lagrangian P) - ordinaryRootClassCapacity A q :=
    sub_pos.mpr (lt_of_not_ge h)
  have hc := happrox _ hε
  linarith

/-- The root-capacity identity for the literal ordinary hypergraph class. -/
theorem ordinaryRootClassCapacity_eq_phi (A : ∀ i, Palette k (W i)) (q : ℕ)
    (hq : 0 < q) (hk : 0 < k) (hA : ∀ i, (A i).tuples.Nonempty) :
    ordinaryRootClassCapacity A q = phi q k (ordinaryDeficientCapacity A) := by
  apply le_antisymm (ordinaryRootClassCapacity_le_phi A q hq hk hA)
  have hmap := Monotone.map_csSup_of_continuousAt
    (continuous_phi q k).continuousAt (phi_mono q k)
    (FinitePalette.values_nonempty (ordinaryDeficientModels_nonempty A hA))
    (FinitePalette.values_bddAbove
      (fun P => Deficient A P.palette ∧ P.palette.Rainbow ∧ P.palette.Symmetric))
  change phi q k (sSup (FinitePalette.values
    (fun P => Deficient A P.palette ∧ P.palette.Rainbow ∧ P.palette.Symmetric))) ≤ _
  rw [hmap]
  apply csSup_le ((FinitePalette.values_nonempty (ordinaryDeficientModels_nonempty A hA)).image _)
  rintro a ⟨b, ⟨P, ⟨hP, _hR, hS⟩, rfl⟩, rfl⟩
  exact phi_lagrangian_le_ordinaryRootClassCapacity A P.palette q hq hk hA hP hS

end SingletonTransfer.Palette
