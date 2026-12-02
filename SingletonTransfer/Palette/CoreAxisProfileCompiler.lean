module

public import SingletonTransfer.Palette.CoreAxisProfileCatalogue
public import SingletonTransfer.Constructions.TypedFaceGluing
public import SingletonTransfer.Constructions.TypedPatternGraphMembership

/-! # An actual finite graph forces common-profile type admissibility

Every actual edge carries one coordinate profile, and that profile agrees
with a single global label on each of its faces of size at least two.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset

universe u v w z y

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s H : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  [∀ i J, Fintype (C i J)]
  {κ : Type y} [Fintype κ] {n : κ → ℕ}
  (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
  (F : ∀ a, KGraph (s + 1) (Fin (n a))) (R : Type*) [Fintype R]

abbrev CompilerVertex :=
  TypedPattern.Vertex (TypeSpace B A) (ProfileCatalogue P F) H (Fintype.card (Option R))

def compilerGraph (hs : s + 1 ≤ H) (hn : ∀ a, n a ≤ H) :
    KGraph (s + 1) (CompilerVertex (H := H) P F R) :=
  TypedPattern.graph Fintype.card_pos (patternOrder P F) (patternType P F)
    (patternOrder_le P F hs hn) (patternGraph P F)

theorem compiler_forces_admissible (hs : s + 1 ≤ H) (hn : ∀ a, n a ≤ H)
    (J : KGraph.JoinPartition F (compilerGraph P F R hs hn) R) :
    ∃ χ : TypeSpace B A → Option R, Admissible P F χ := by
  obtain ⟨χ, hχ⟩ := TypedPattern.admissible_of_joinPartition F (patternOrder P F)
    (patternType P F) (patternOrder_le P F hs hn) (patternGraph P F) J
  exact ⟨χ, admissible_of_profile_catalogue P F χ hχ⟩

theorem exists_compiler_edge_profiles [∀ i J, Nonempty (C i J)]
    (hs : s + 1 ≤ H) (hn : ∀ a, n a ≤ H) :
    ∃ labels : Finset (CompilerVertex (H := H) P F R) → Profiles C,
      ∀ E ∈ (compilerGraph P F R hs hn).edges, ∃ p : Profiles C,
        E.image Prod.fst ∈ (profileGraph P p).edges ∧
        ∀ J ⊆ E, 2 ≤ J.card → labels J = p := by
  let b := patternOrder P F
  let type := patternType P F
  let hb := patternOrder_le P F hs hn
  obtain ⟨labels, hlabels⟩ := TypedPattern.exists_consistent_face_labels
    (q := Fintype.card (Option R)) Fintype.card_pos b type hb
    (fun _ : Finset (TypeSpace B A) => Profiles C)
    (fun p _ _ => patternProfile P F p)
  refine ⟨labels, ?_⟩
  intro E hE
  obtain ⟨e, E₀, hE₀, heq⟩ := (TypedPattern.mem_graph_iff
    Fintype.card_pos b type hb (patternGraph P F) E).mp hE
  refine ⟨patternProfile P F e.1, ?_, ?_⟩
  · rw [← heq, image_image]
    exact pattern_profile_edge P F e.1 E₀ hE₀
  · intro J hJ hc
    have hsup : J ⊆ TypedPattern.occurrenceSupport b type e.1 e.2.1 e.2.2.val := by
      intro v hv
      have hvE := hJ hv
      rw [← heq] at hvE
      obtain ⟨d, _, rfl⟩ := mem_image.mp hvE
      exact (FiniteCSP.System.mem_support _ _).mpr ⟨d, rfl⟩
    let J₀ := TypedPattern.pullFace b type e.1 e.2.1 e.2.2.val J
    have hJ₀ : 2 ≤ J₀.card := by
      rw [TypedPattern.card_pullFace b type e.1 e.2.1 e.2.2.val J hsup]
      exact hc
    have h := hlabels e J₀ hJ₀
    rw [TypedPattern.image_pullFace b type e.1 e.2.1 e.2.2.val J hsup] at h
    exact eq_of_heq h

end SingletonTransfer.CoreAxis
