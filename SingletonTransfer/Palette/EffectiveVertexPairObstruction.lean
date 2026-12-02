module

public import SingletonTransfer.Palette.EffectiveRootLocalToGlobal
public import SingletonTransfer.Palette.VertexPairBoundedObstruction

/-! Bounded actual obstructions at the displayed computable local cutoff. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette
open scoped BigOperators
open WeightedKernel
universe u v w
variable {ι : Type u} {W : ι → Type v} [Fintype ι] [∀ i, Fintype (W i)]
attribute [local instance] Classical.propDecidable

theorem effectiveVertexPairLocalBound_obstruction
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (q : ℕ) (hq : 5 ≤ q) (H : ℕ) (hH3 : 3 ≤ H) (hH : ∀ i, Fintype.card (W i) ≤ H) :
    ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) (1-(effectiveForbiddenGap A : ℝ)) →
      deficientCoordinateCapacity A ≤ a →
      ∀ (V : Type w) [Fintype V] (P : Palette 3 V), phi q 3 a < coordinateDegreeCapacity P →
      ∃ S : Finset V, S.card ≤ effectiveVertexPairLocalBound A q hq H ∧
        ¬ ∃ ρ : S → Option (Fin q), ValidRootLabelling A (P.induce S) ρ := by
  let M := effectiveVertexPairLocalBound A q hq H
  obtain ⟨_hM,hglobal⟩ := effectiveVertexPairLocalBound_spec A hA q hq H hH3 hH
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

end SingletonTransfer.Palette
