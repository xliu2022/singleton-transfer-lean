module

public import SingletonTransfer.Cherry.ExplicitSeedPalette
public import SingletonTransfer.Theorems.CherrySeedSequence
public import SingletonTransfer.Hypergraph.PairRootObstruction
public import SingletonTransfer.Hypergraph.PairRootTransport

/-! The explicit rationally weighted palette excludes the actual executable
sequence in every vertex order. This lower construction does not assume the
still separate upper bound for the K₅³ seed. -/

@[expose] public section

namespace SingletonTransfer.CherrySeed

open Palette WeightedKernel

universe u

theorem seedRootLabel_none_data {q : ℕ} {c : SeedRootColor q}
    (hc : seedRootLabel c = none) : Sum.inl (seedDataValue c) = c := by
  cases c with
  | inl a => rfl
  | inr a => cases hc

def explicitSeedDataHom {q : ℕ} {V : Type u} {P : Palette 3 V}
    (χ : Hom P (explicitSeedPalette q))
    (hχ : ∀ v, seedRootLabel (χ v) = none) : Hom P ternaryPalette where
  toFun := seedDataValue ∘ χ
  map_tuple := by
    intro t ht
    have h := χ.map_tuple t ht
    have he : Sum.inl ∘ (seedDataValue ∘ χ ∘ t) = χ ∘ t := by
      funext i
      exact seedRootLabel_none_data (hχ (t i))
    rw [← he, mem_explicitSeedPalette_data] at h
    exact h

noncomputable def explicitSeedRootPartition {q : ℕ} {V : Type u} {P : Palette 3 V}
    (χ : Hom P (explicitSeedPalette q)) :
    JoinPartition (FaceFamily.palette (fun _ : Unit => KGraph.cliqueFive)) P (Fin q) where
  color := seedRootLabel ∘ χ
  independent := by
    intro a t ht hmono
    exact ((mem_explicitSeedPalette q _).mp (χ.map_tuple t ht)).1 a hmono
  data_free := by
    intro j f
    by_contra hn
    push Not at hn
    exact ternary_deficient j ⟨explicitSeedDataHom (χ.comp f.toHom) hn⟩

theorem explicitSeedPalette_sequence_deficient (q : ℕ) :
    Deficient (FaceFamily.palette (fun _ : Unit => sequenceGraph q))
      (explicitSeedPalette q) := by
  intro j
  rintro ⟨χ⟩
  have hlabels := ((sequenceGraph_spec q).2.2.1).relabel j.2
  exact hlabels.not_joinPartition (fun _ : Unit => KGraph.cliqueFive)
    ((sequenceGraph q).relabel j.2) ⟨explicitSeedRootPartition χ⟩

theorem sequenceGraph_explicit_lower_bound (q : ℕ) :
    (2 * (q : ℝ) + 1) / (2 * (q : ℝ) + 3) ≤
      CherryDensity.density (fun _ : Unit => sequenceGraph q) := by
  exact CherryDensity.le_density_of_weighted_palette
    (fun _ : Unit => sequenceGraph q) (fun _ => (sequenceGraph_spec q).1)
    (explicitSeedPalette q) (explicitSeedWeight q) (explicitSeedWeight_probability q)
    (explicitSeedPalette_completionDegree q) (explicitSeedPalette_sequence_deficient q)

theorem explicitSeedPalette_no_sequence_colouring (q : ℕ)
    (o : LinearOrder (Fin (sequenceOrder q))) :
    letI : LinearOrder (Fin (sequenceOrder q)) := o
    ¬ Nonempty (KGraph.FaceColouring (sequenceGraph q) (explicitSeedPalette q)) := by
  let : LinearOrder (Fin (sequenceOrder q)) := o
  exact FaceFamily.not_colouring_of_deficient
    (fun _ : Unit => sequenceGraph q) (explicitSeedPalette_sequence_deficient q) ()

end SingletonTransfer.CherrySeed
