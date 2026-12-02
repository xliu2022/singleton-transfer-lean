module

public import SingletonTransfer.Hypergraph.PairRootLabels
public import Mathlib.Data.Nat.Find

/-! Finite decisions and a terminating size search for the stronger pair-label compiler. -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w
variable {k q : ℕ} {V : Type u} {W : Type v}

instance decidableMonochromaticRoot [Fintype V] [DecidableEq V]
    (H : KGraph k V) (ρ : Face (k-1) V → Option (Fin q)) :
    Decidable (MonochromaticRoot H ρ) := by
  unfold MonochromaticRoot
  infer_instance

def allFaceDataCopyTest [DecidableEq W] (F : KGraph k V) (H : KGraph k W)
    (ρ : Face (k-1) W → Option (Fin q)) : Prop :=
  ∃ f : V → W, ∃ hf : Function.Injective f,
    (∀ e ∈ F.edges, e.image f ∈ H.edges) ∧
      ∀ s : Face (k-1) V, ρ (Face.map ⟨f,hf⟩ s) = none

instance decidableAllFaceDataCopyTest [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (F : KGraph k V) (H : KGraph k W)
    (ρ : Face (k-1) W → Option (Fin q)) : Decidable (allFaceDataCopyTest F H ρ) := by
  unfold allFaceDataCopyTest
  infer_instance

theorem allFaceDataCopyTest_iff [DecidableEq W] (F : KGraph k V) (H : KGraph k W)
    (ρ : Face (k-1) W → Option (Fin q)) : allFaceDataCopyTest F H ρ ↔ AllFaceDataCopy F H ρ := by
  constructor
  · rintro ⟨f,hf,hmap,hdata⟩
    exact ⟨{toFun := f,injective := hf,map_edge := hmap},hdata⟩
  · rintro ⟨f,hdata⟩
    exact ⟨f,f.injective,f.map_edge,hdata⟩

instance decidableAllFaceDataCopy [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (F : KGraph k V) (H : KGraph k W) (ρ : Face (k-1) W → Option (Fin q)) :
    Decidable (AllFaceDataCopy F H ρ) :=
  decidable_of_iff (allFaceDataCopyTest F H ρ) (allFaceDataCopyTest_iff F H ρ)

variable {ι : Type u} {C : ι → Type v} {X : Type w}

instance decidableFullPairRootDichotomy [Fintype ι] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] [Fintype X] [DecidableEq X]
    (F : ∀ i, KGraph k (C i)) (H : KGraph k X) (q : ℕ) :
    Decidable (fullPairRootDichotomy F H q) := by
  unfold fullPairRootDichotomy
  infer_instance

end SingletonTransfer.KGraph

namespace SingletonTransfer.Palette

universe u v w
variable {k : ℕ} {ι : Type u} {A : ι → Type v} {C : Type w}
  [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [Fintype C] [DecidableEq C]

def pairFaceRealizationTest (F : ∀ i, KGraph k (A i)) (P : Palette k C) (q n : ℕ)
    (χ : Face (k-1) (Fin n) → C) : Prop :=
  (P.graphOfFaceColours χ).edges.Nonempty ∧
    KGraph.fullPairRootDichotomy F (P.graphOfFaceColours χ) q

instance (F : ∀ i, KGraph k (A i)) (P : Palette k C) (q n : ℕ)
    (χ : Face (k-1) (Fin n) → C) : Decidable (pairFaceRealizationTest F P q n χ) := by
  unfold pairFaceRealizationTest
  infer_instance

def pairFaceRealizationCandidates (F : ∀ i, KGraph k (A i)) (P : Palette k C) (q n : ℕ) :
    Finset (Face (k-1) (Fin n) → C) := Finset.univ.filter (pairFaceRealizationTest F P q n)

@[simp] theorem mem_pairFaceRealizationCandidates
    (F : ∀ i, KGraph k (A i)) (P : Palette k C) (q n : ℕ) (χ : Face (k-1) (Fin n) → C) :
    χ ∈ pairFaceRealizationCandidates F P q n ↔ pairFaceRealizationTest F P q n χ := by
  simp [pairFaceRealizationCandidates]

def firstPairFaceRealizationSize (F : ∀ i, KGraph k (A i)) (P : Palette k C) (q : ℕ)
    (h : ∃ n, ∃ χ, pairFaceRealizationTest F P q n χ) : ℕ := Nat.find h

theorem firstPairFaceRealizationSize_spec
    (F : ∀ i, KGraph k (A i)) (P : Palette k C) (q : ℕ)
    (h : ∃ n, ∃ χ, pairFaceRealizationTest F P q n χ) :
    (pairFaceRealizationCandidates F P q (firstPairFaceRealizationSize F P q h)).Nonempty := by
  obtain ⟨χ,hχ⟩ := Nat.find_spec h
  exact ⟨χ,(mem_pairFaceRealizationCandidates F P q _ χ).mpr hχ⟩

end SingletonTransfer.Palette
