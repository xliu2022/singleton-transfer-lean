module

public import SingletonTransfer.Palette.VertexPairCatalogue
public import SingletonTransfer.Palette.UniformDegreeGuard
public import SingletonTransfer.Palette.VertexPairBoundedObstruction
public import SingletonTransfer.Palette.ForbiddenGap

/-!
# Every palette above the transformed degree capacity receives the catalogue

The uniform bound is chosen before the target palette. A rainbow sample
preserves its strict degree gap, a bounded invalid induced palette is
retained by an explicit uniform guard, and that guard is an actual entry
of the finite catalogue. Only the preceding local-obstruction cutoff is
existential; once a cutoff is supplied, catalogue enumeration is executable.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel

universe u v w
variable {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem exists_vertexPair_catalogue_receiving_bound
    (A : ∀ i, Palette 3 (C i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (hR : ∀ i, (A i).Rainbow) (q : ℕ) (hq : 5 ≤ q)
    (H : ℕ) (hsize : ∀ i, Fintype.card (C i) ≤ H) :
    ∃ b : ℕ, ∀ (V : Type w) [Fintype V] (P : Palette 3 V),
      rootCoordinateCapacity A q < coordinateDegreeCapacity P →
      Nonempty (Hom (VertexPairCatalogue.encodedProduct A q b).palette P) := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  let κ : ℝ := 1 / ((A i₀).tuples.card : ℝ)
  have he : (0 : ℝ) < (A i₀).tuples.card := Nat.cast_pos.mpr (hA i₀).card_pos
  have he1 : (1 : ℝ) ≤ (A i₀).tuples.card := by exact_mod_cast (hA i₀).card_pos
  have hκ : 0 < κ := one_div_pos.mpr he
  have hκone : κ ≤ 1 := (div_le_one he).mpr he1
  let a := deficientCoordinateCapacity A
  have ha0 : 0 ≤ a := deficientCoordinateCapacity_nonneg A hA
  have ha1 : a ≤ 1 - κ :=
    (deficientCoordinateCapacity_le_deficientCapacity A hA (by decide)).trans
      (deficientCapacity_le_one_sub_inv_card A hA i₀ (hR i₀))
  obtain ⟨M, _, hobstruct⟩ := exists_vertexPair_bounded_root_obstruction.{u,v,0}
    A hA q hq hκ hκone (max 3 H) (le_max_left _ _)
    (fun i => (hsize i).trans (le_max_right _ _))
  refine ⟨degreeGuardOrderBound M (q ^ 2), ?_⟩
  intro V _ P hdense
  have hβ : rootCoordinateCapacity A q = phi q 3 a :=
    rootCoordinateCapacity_eq_phi A q hq hA
  rw [hβ] at hdense
  have hnonempty : Nonempty V := by
    by_contra hn
    let : IsEmpty V := not_nonempty_iff.mp hn
    rw [coordinateDegreeCapacity_of_isEmpty P (by decide)] at hdense
    exact (not_lt_of_ge (phi_nonneg q 3 ha0)) hdense
  let := hnonempty
  let ξ := (coordinateDegreeCapacity P - phi q 3 a) / 2
  have hξ : 0 < ξ := by dsimp only [ξ]; linarith only [hdense]
  obtain ⟨n, hn, hsample⟩ := exists_bounded_rainbow_near_coordinateCapacity.{w} hξ 0
  obtain ⟨Q, hQ, ⟨f⟩, hdegree⟩ := hsample V P
  have hnpos : 0 < n := by omega
  have hw := isProbabilityWeight_uniformFinWeight hnpos
  have hwpos (x : Fin n) : 0 < uniformFinWeight n x :=
    div_pos zero_lt_one (Nat.cast_pos.mpr hnpos)
  have hgap : phi q 3 a < coordinateDegreeCapacity P - ξ := by
    dsimp only [ξ]
    linarith only [hdense]
  have hQcap : phi q 3 a < coordinateDegreeCapacity Q :=
    hgap.trans_le (hdegree.le_capacity_of_probabilityWeight Q (by decide) hw)
  obtain ⟨B, hBsize, hBbad⟩ := hobstruct a ⟨ha0, ha1⟩ le_rfl (Fin n) Q hQcap
  obtain ⟨G, hGpos, hGsize, hGrainbow, ⟨g⟩, ⟨h⟩, hGdegree⟩ :=
    exists_uniform_degree_guard Q hQ hw hdegree M (q ^ 2) (by nlinarith only [hq])
      B (fun x _ => hwpos x) hBsize
  have hGbad : ¬ ∃ ρ : Fin G.order → Option (Fin q), ValidRootLabelling A G.palette ρ := by
    rintro ⟨ρ, hρ⟩
    exact hBbad ⟨ρ ∘ g, hρ.precomp g⟩
  have hmargin : shadowSelectorThreshold q < coordinateDegreeCapacity P - ξ - 3 / (q ^ 2 : ℕ) := by
    have hzero := ternary_phi_zero_gap q hq
    have hmono := phi_mono q 3 ha0
    dsimp only [shadowSelectorThreshold]
    norm_num only [Nat.cast_pow, div_eq_mul_inv] at hzero ⊢
    linarith only [hzero, hmono, hgap]
  have hcert : UniformAverageDegreeCertificate G.palette q := by
    apply (uniformAverageDegreeCertificate_iff G.palette q).mpr
    intro x
    have hlow : G.palette.CoordinateDegreeAtLeast (uniformFinWeight G.order)
        (coordinateDegreeCapacity P - ξ - 3 / (q ^ 2 : ℕ)) :=
      fun s y _ => (hGdegree s y).le
    exact hmargin.trans_le (hlow.average_le
      (div_pos zero_lt_one (Nat.cast_pos.mpr hGpos)))
  let entry : VertexPairCatalogue A q (degreeGuardOrderBound M (q ^ 2)) :=
    VertexPairCatalogue.ofFinitePalette G hGsize ⟨hGpos, hGrainbow, hGbad, hcert⟩
  exact ⟨((f.comp h).comp (VertexPairCatalogue.projection A q _ entry)).comp
    (VertexPairCatalogue.fromEncodedProduct A q _)⟩

end SingletonTransfer.Palette
