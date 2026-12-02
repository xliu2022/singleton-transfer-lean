module

public import SingletonTransfer.Hypergraph.RootFaceLabels
public import Mathlib.Data.Nat.Find

/-!
# Finite decisions for face-label obstructions

Root repetitions are checked on the finite edge and face sets. An all-star
copy is checked by enumerating vertex functions, testing injectivity and
edge preservation, and then inspecting every source edge-face. These are
executable decisions for the original predicates involving actual embeddings.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w

variable {k q : ℕ} {V : Type u} {W : Type v}

instance decidableRepeatedRoot [Fintype V] [DecidableEq V] (H : KGraph k V)
    (ρ : Face (k - 1) V → Option (Fin q)) : Decidable (RepeatedRoot H ρ) := by
  unfold RepeatedRoot
  infer_instance

/-- A finite search over vertex maps, with no enumeration of proof objects. -/
def allStarCopyTest [DecidableEq W] (F : KGraph k V) (H : KGraph k W)
    (ρ : Face (k - 1) W → Option (Fin q)) : Prop :=
  ∃ f : V → W, ∃ hf : Function.Injective f,
    (∀ e ∈ F.edges, e.image f ∈ H.edges) ∧
      ∀ e ∈ F.edges, ∀ s : Face (k - 1) V,
        s.val ⊆ e → ρ (Face.map ⟨f, hf⟩ s) = none

instance decidableAllStarCopyTest [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (F : KGraph k V) (H : KGraph k W)
    (ρ : Face (k - 1) W → Option (Fin q)) : Decidable (allStarCopyTest F H ρ) := by
  unfold allStarCopyTest
  infer_instance

theorem allStarCopyTest_iff [DecidableEq W] (F : KGraph k V) (H : KGraph k W)
    (ρ : Face (k - 1) W → Option (Fin q)) :
    allStarCopyTest F H ρ ↔ AllStarCopy F H ρ := by
  constructor
  · rintro ⟨f, hf, hmap, hstar⟩
    exact ⟨{ toFun := f, map_edge := hmap, injective := hf }, hstar⟩
  · rintro ⟨f, hstar⟩
    exact ⟨f, f.injective, f.map_edge, hstar⟩

instance decidableAllStarCopy [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (F : KGraph k V) (H : KGraph k W)
    (ρ : Face (k - 1) W → Option (Fin q)) : Decidable (AllStarCopy F H ρ) :=
  decidable_of_iff (allStarCopyTest F H ρ) (allStarCopyTest_iff F H ρ)

variable {ι : Type u} {A : ι → Type v} {X : Type w}

/-- Every labeling either repeats a root on an edge or leaves an actual
copy of one input graph entirely in the data part. -/
def rootFaceDichotomy [DecidableEq X] (F : ∀ i, KGraph k (A i))
    (H : KGraph k X) (q : ℕ) : Prop :=
  ∀ ρ : Face (k - 1) X → Option (Fin q),
    RepeatedRoot H ρ ∨ ∃ i, AllStarCopy (F i) H ρ

instance decidableRootFaceDichotomy [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [Fintype X] [DecidableEq X] (F : ∀ i, KGraph k (A i))
    (H : KGraph k X) (q : ℕ) : Decidable (rootFaceDichotomy F H q) := by
  unfold rootFaceDichotomy
  infer_instance

end SingletonTransfer.KGraph

namespace SingletonTransfer.Palette

universe u v w

variable {k : ℕ} {ι : Type u} {A : ι → Type v} {C : Type w}

/-- The finite certificate searched for by the effective face compiler. -/
def faceRealizationTest [Fintype C] [DecidableEq C]
    (F : ∀ i, KGraph k (A i)) (P : Palette k C) (q n : ℕ)
    (χ : Face (k - 1) (Fin n) → C) : Prop :=
  (P.graphOfFaceColours χ).edges.Nonempty ∧
    KGraph.rootFaceDichotomy F (P.graphOfFaceColours χ) q

instance decidableFaceRealizationTest [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [Fintype C] [DecidableEq C] (F : ∀ i, KGraph k (A i))
    (P : Palette k C) (q n : ℕ) (χ : Face (k - 1) (Fin n) → C) :
    Decidable (faceRealizationTest F P q n χ) := by
  unfold faceRealizationTest
  infer_instance

variable [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [Fintype C] [DecidableEq C]

/-- All successful colourings at a specified number of vertices. -/
def faceRealizationCandidates (F : ∀ i, KGraph k (A i))
    (P : Palette k C) (q n : ℕ) : Finset (Face (k - 1) (Fin n) → C) :=
  Finset.univ.filter (faceRealizationTest F P q n)

@[simp] theorem mem_faceRealizationCandidates (F : ∀ i, KGraph k (A i))
    (P : Palette k C) (q n : ℕ) (χ : Face (k - 1) (Fin n) → C) :
    χ ∈ faceRealizationCandidates F P q n ↔ faceRealizationTest F P q n χ := by
  simp [faceRealizationCandidates]

/-- Search increasing host sizes. The existence proof establishes termination
and is erased when the search is executed. -/
def firstFaceRealizationSize (F : ∀ i, KGraph k (A i)) (P : Palette k C) (q : ℕ)
    (h : ∃ n, ∃ χ, faceRealizationTest F P q n χ) : ℕ :=
  Nat.find h

theorem firstFaceRealizationSize_spec (F : ∀ i, KGraph k (A i))
    (P : Palette k C) (q : ℕ)
    (h : ∃ n, ∃ χ, faceRealizationTest F P q n χ) :
    (faceRealizationCandidates F P q (firstFaceRealizationSize F P q h)).Nonempty := by
  obtain ⟨χ, hχ⟩ := Nat.find_spec h
  exact ⟨χ, (mem_faceRealizationCandidates F P q _ χ).mpr hχ⟩

theorem firstFaceRealizationSize_min (F : ∀ i, KGraph k (A i))
    (P : Palette k C) (q : ℕ)
    (h : ∃ n, ∃ χ, faceRealizationTest F P q n χ)
    (n : ℕ) (χ : Face (k - 1) (Fin n) → C)
    (hχ : faceRealizationTest F P q n χ) :
    firstFaceRealizationSize F P q h ≤ n :=
  Nat.find_min' h ⟨χ, hχ⟩

end SingletonTransfer.Palette
