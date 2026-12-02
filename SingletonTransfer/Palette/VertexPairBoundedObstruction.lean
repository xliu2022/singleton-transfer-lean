module

public import SingletonTransfer.Palette.RootLocalToGlobal
public import SingletonTransfer.Palette.BoundedRainbowCoordinateDegree
public import SingletonTransfer.Constructions.RootCoordinateClassCapacity

/-!
# Unconditional bounded vertex-pair obstructions

The cutoff is independent of the actual deficient capacity and of every
host alphabet. A genuine rainbow sample preserves any strict degree gap.
Its small invalid induced palette projects to a small induced palette of
the original host; validity would pull back through that actual map.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w
variable {ι : Type u} {W : ι → Type v} [∀ i, Fintype (W i)]

attribute [local instance] Classical.propDecidable

omit [∀ i, Fintype (W i)] in
theorem ValidRootLabelling.coordinateDegreeCapacity_le_phi
    {A : ∀ i, Palette 3 (W i)} (hA : ∀ i, (A i).tuples.Nonempty)
    {q : ℕ} (hq : 5 ≤ q) {V : Type w} [Fintype V]
    {P : Palette 3 V} {ρ : V → Option (Fin q)} (h : ValidRootLabelling A P ρ)
    {a : ℝ} (ha : deficientCoordinateCapacity A ≤ a) :
    coordinateDegreeCapacity P ≤ phi q 3 a := by
  classical
  calc
    _ ≤ coordinateDegreeCapacity ((P.induce (rootDataColors ρ)).rootExtension q) :=
      (rootLabellingHom P ρ h.1).coordinateDegreeCapacity_le
    _ ≤ rootCoordinateCapacity A q :=
      coordinateDegreeCapacity_le_rootCoordinateCapacity (h.2.rootExtension q)
    _ = phi q 3 (deficientCoordinateCapacity A) := rootCoordinateCapacity_eq_phi A q hq hA
    _ ≤ phi q 3 a := phi_mono q 3 ha

/-- A single host-independent bound detects every strict excess above the
transformed coordinate-degree capacity, for arbitrary palettes. -/
theorem exists_vertexPair_bounded_root_obstruction
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (q : ℕ) (hq : 5 ≤ q) {κ : ℝ} (hκ : 0 < κ) (hκone : κ ≤ 1)
    (H : ℕ) (hH3 : 3 ≤ H) (hH : ∀ i, Fintype.card (W i) ≤ H) :
    ∃ M : ℕ, 0 < M ∧ ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) (1 - κ) →
      deficientCoordinateCapacity A ≤ a →
      ∀ (V : Type w) [Fintype V] (P : Palette 3 V), phi q 3 a < coordinateDegreeCapacity P →
      ∃ S : Finset V, S.card ≤ M ∧
        ¬ ∃ ρ : S → Option (Fin q), ValidRootLabelling A (P.induce S) ρ := by
  obtain ⟨M, hM, hglobal⟩ := exists_root_local_to_global_degree_bound A hA q hq hκ hκone H hH3 hH
  refine ⟨M, hM, ?_⟩
  intro a ha hcap V _ P hdense
  classical
  have hβ : 0 ≤ phi q 3 a := phi_nonneg q 3 ha.1
  have hnonempty : Nonempty V := by
    by_contra hn
    let : IsEmpty V := not_nonempty_iff.mp hn
    rw [coordinateDegreeCapacity_of_isEmpty P (by decide)] at hdense
    exact (not_lt_of_ge hβ) hdense
  let := hnonempty
  let ξ : ℝ := (coordinateDegreeCapacity P - phi q 3 a) / 2
  have hξ : 0 < ξ := by dsimp only [ξ]; linarith only [hdense]
  obtain ⟨m, hm, hsample⟩ := exists_bounded_rainbow_near_coordinateCapacity.{w} hξ 0
  obtain ⟨Q, hQ, ⟨f⟩, hdegree⟩ := hsample V P
  have hmpos : 0 < m := by omega
  have hprob := isProbabilityWeight_uniformFinWeight hmpos
  have hpos (x : Fin m) : 0 < uniformFinWeight m x :=
    div_pos zero_lt_one (Nat.cast_pos.mpr hmpos)
  have hgap : phi q 3 a < coordinateDegreeCapacity P - ξ := by
    dsimp only [ξ]
    linarith only [hdense]
  have hnotlocal : ¬ LocallyRootLabelled A Q q M := by
    intro hlocal
    obtain ⟨ρ, hρ⟩ := hglobal a ha hcap m (uniformFinWeight m) hprob hpos Q hQ
      (hdegree.mono hgap.le) hlocal
    have hlower := hdegree.le_capacity_of_probabilityWeight Q (by decide) hprob
    have hupper := hρ.coordinateDegreeCapacity_le_phi hA hq hcap
    exact (not_lt_of_ge (hlower.trans hupper)) hgap
  have hex : ∃ S : Finset (Fin m), S.card ≤ M ∧
      ¬ ∃ ρ : S → Option (Fin q), ValidRootLabelling A (Q.induce S) ρ := by
    by_contra! hn
    exact hnotlocal hn
  obtain ⟨S, hSc, hS⟩ := hex
  let U := S.image f
  have hinto : ∀ x ∈ S, f x ∈ U := fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩
  let g : Hom (Q.induce S) (P.induce U) := f.induce S U hinto
  refine ⟨U, Finset.card_image_le.trans hSc, ?_⟩
  rintro ⟨ρ, hρ⟩
  exact hS ⟨ρ ∘ g, hρ.precomp g⟩

/-- The obstruction excludes actual homomorphisms into every finite
member of the literal root-deletion class. -/
theorem exists_vertexPair_bounded_rootClass_obstruction
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (q : ℕ) (hq : 5 ≤ q) {κ : ℝ} (hκ : 0 < κ) (hκone : κ ≤ 1)
    (H : ℕ) (hH3 : 3 ≤ H) (hH : ∀ i, Fintype.card (W i) ≤ H) :
    ∃ M : ℕ, 0 < M ∧ ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) (1 - κ) →
      deficientCoordinateCapacity A ≤ a →
      ∀ (V : Type w) [Fintype V] (P : Palette 3 V), phi q 3 a < coordinateDegreeCapacity P →
      ∃ S : Finset V, S.card ≤ M ∧
        ∀ T : FinitePalette 3, RootClass A q T.palette → ¬ Nonempty (Hom (P.induce S) T.palette) := by
  obtain ⟨M, hM, hobstruct⟩ := exists_vertexPair_bounded_root_obstruction.{u,v,w}
    A hA q hq hκ hκone H hH3 hH
  refine ⟨M, hM, ?_⟩
  intro a ha hcap V _ P hdense
  obtain ⟨S, hS, hbad⟩ := hobstruct a ha hcap V P hdense
  refine ⟨S, hS, ?_⟩
  intro T hT hhom
  exact hbad ((exists_rootClass_hom_iff_rootLabelling A (P.induce S)).mp ⟨T, hT, hhom⟩)

end SingletonTransfer.Palette
