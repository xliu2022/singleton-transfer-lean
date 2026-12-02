module

public import SingletonTransfer.Palette.CoreAxisColouredPatterns
public import SingletonTransfer.Palette.TypedPatternCatalogue
public import SingletonTransfer.Constructions.TypedFaceGluing
public import SingletonTransfer.Constructions.TypedPatternGraphMembership

/-!
# The universal compiler for every coloured product pattern

The catalogue contains every vertex type assignment and every assignment
of face indices to actual faces. No common-profile restriction is imposed.
The type domain is an arbitrary finite family of points retaining an
auxiliary coordinate; in particular it can be exactly the zero/one-core
axis space in the manuscript.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset

universe u v w z y x a b

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  [∀ i J, Fintype (C i J)]
  {Q : Type y} [Fintype Q] [DecidableEq Q]
  (qType : Q → TypeSpace B A)
  (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
  {κ : Type x} [Fintype κ] {n : κ → ℕ}
  (F : ∀ a, KGraph (s + 1) (Fin (n a)))

abbrev ColouredDecoration (b : ℕ) := (Fin b → Q) × (Finset (Fin b) → Profiles C)

abbrev AcceptedColouredPattern {b : ℕ} (G : KGraph (s + 1) (Fin b)) :=
  {d : ColouredDecoration (C := C) (Q := Q) b //
    ColouredPattern P G (qType ∘ d.1) d.2}

abbrev ColouredCatalogue :=
  AcceptedColouredPattern qType P (TypedFaceRule.singleEdge (s + 1)) ⊕
    Σ a, AcceptedColouredPattern qType P (F a)

instance : Fintype (ColouredCatalogue qType P F) := inferInstanceAs
  (Fintype (AcceptedColouredPattern qType P (TypedFaceRule.singleEdge (s + 1)) ⊕
    Σ a, AcceptedColouredPattern qType P (F a)))

def colouredPatternOrder : ColouredCatalogue qType P F → ℕ
  | Sum.inl _ => s + 1
  | Sum.inr p => n p.1

def colouredPatternType :
    ∀ p : ColouredCatalogue qType P F, Fin (colouredPatternOrder qType P F p) → Q
  | Sum.inl p => p.val.1
  | Sum.inr p => p.2.val.1

def colouredPatternGraph :
    ∀ p : ColouredCatalogue qType P F, KGraph (s + 1) (Fin (colouredPatternOrder qType P F p))
  | Sum.inl _ => TypedFaceRule.singleEdge (s + 1)
  | Sum.inr p => F p.1

def colouredPatternLabels :
    ∀ p : ColouredCatalogue qType P F,
      Finset (Fin (colouredPatternOrder qType P F p)) → Profiles C
  | Sum.inl p => p.val.2
  | Sum.inr p => p.2.val.2

omit [Fintype I] [DecidableEq I] [Nonempty I]
  [∀ i J, Fintype (C i J)] [Fintype Q] [DecidableEq Q] [Fintype κ] in
theorem colouredPattern_valid (p : ColouredCatalogue qType P F) :
    ColouredPattern P (colouredPatternGraph qType P F p)
      (qType ∘ colouredPatternType qType P F p) (colouredPatternLabels qType P F p) := by
  cases p with
  | inl p => exact p.property
  | inr p => exact p.2.property

omit [Fintype I] [DecidableEq I] [Nonempty I]
  [∀ i J, Fintype (C i J)] [Fintype Q] [DecidableEq Q] [Fintype κ] in
theorem colouredPatternOrder_le {H : ℕ} (hs : s + 1 ≤ H) (hn : ∀ a, n a ≤ H)
    (p : ColouredCatalogue qType P F) : colouredPatternOrder qType P F p ≤ H := by
  cases p with
  | inl _ => exact hs
  | inr p => exact hn p.1

/-- Exact manuscript admissibility: all coloured edge patterns and all
coloured input patterns, with independently chosen actual face indices. -/
def ColouredAdmissible {R : Type*} (χ : Q → Option R) : Prop :=
  (∀ (t : Fin (s + 1) → Q) (labels : Finset (Fin (s + 1)) → Profiles C),
    ColouredPattern P (TypedFaceRule.singleEdge (s + 1)) (qType ∘ t) labels →
      ∀ l, ¬ ∀ j, χ (t j) = some l) ∧
  (∀ a (t : Fin (n a) → Q) (labels : Finset (Fin (n a)) → Profiles C),
    ColouredPattern P (F a) (qType ∘ t) labels → ∃ j, χ (t j) ≠ none)

omit [Fintype I] [DecidableEq I] [Nonempty I]
  [∀ i J, Fintype (C i J)] [Fintype Q] [DecidableEq Q] [Fintype κ] in
theorem colouredAdmissible_of_catalogue {R : Type*} (χ : Q → Option R)
    (hχ : TypedPattern.Admissible F (colouredPatternOrder qType P F)
      (colouredPatternType qType P F) (colouredPatternGraph qType P F) χ) :
    ColouredAdmissible qType P F χ := by
  constructor
  · intro t labels hvalid l hcolor
    let p : ColouredCatalogue qType P F := Sum.inl ⟨⟨t, labels⟩, hvalid⟩
    obtain ⟨J, hJ⟩ := hχ p
    apply J.independent l univ (mem_singleton_self _)
    intro j _
    rw [hJ]
    exact hcolor j
  · intro a t labels hvalid
    let p : ColouredCatalogue qType P F := Sum.inr ⟨a, ⟨⟨t, labels⟩, hvalid⟩⟩
    obtain ⟨J, hJ⟩ := hχ p
    obtain ⟨j, hj⟩ := J.data_free a (KGraph.Embedding.refl (F a))
    refine ⟨j, ?_⟩
    have hc : J.color j = χ (t j) := congrFun hJ j
    exact fun he => hj (hc.trans he)

variable (R : Type a) [Fintype R] {H : ℕ}

abbrev ColouredCompilerVertex :=
  TypedPattern.Vertex Q (ColouredCatalogue qType P F) H (Fintype.card (Option R))

def colouredCompilerGraph (hs : s + 1 ≤ H) (hn : ∀ a, n a ≤ H) :
    KGraph (s + 1) (ColouredCompilerVertex (H := H) qType P F R) :=
  TypedPattern.graph Fintype.card_pos (colouredPatternOrder qType P F)
    (colouredPatternType qType P F) (colouredPatternOrder_le qType P F hs hn)
    (colouredPatternGraph qType P F)

omit [Nonempty I] in
theorem colouredCompiler_forces_admissible (hs : s + 1 ≤ H) (hn : ∀ a, n a ≤ H)
    (J : KGraph.JoinPartition F (colouredCompilerGraph qType P F R hs hn) R) :
    ∃ χ : Q → Option R, ColouredAdmissible qType P F χ := by
  obtain ⟨χ, hχ⟩ := TypedPattern.admissible_of_joinPartition F
    (colouredPatternOrder qType P F) (colouredPatternType qType P F)
    (colouredPatternOrder_le qType P F hs hn) (colouredPatternGraph qType P F) J
  exact ⟨χ, colouredAdmissible_of_catalogue qType P F χ hχ⟩

omit [Nonempty I] in
theorem exists_coloured_compiler_labels [∀ i J, Nonempty (C i J)]
    (hs : s + 1 ≤ H) (hn : ∀ a, n a ≤ H) :
    ∃ labels : Finset (ColouredCompilerVertex (H := H) qType P F R) → Profiles C,
      ColouredPattern P (colouredCompilerGraph qType P F R hs hn)
        (qType ∘ Prod.fst) labels := by
  let b := colouredPatternOrder qType P F
  let type := colouredPatternType qType P F
  let hb := colouredPatternOrder_le qType P F hs hn
  obtain ⟨labels, hlabels⟩ := TypedPattern.exists_consistent_face_labels
    (q := Fintype.card (Option R)) Fintype.card_pos b type hb
    (fun _ : Finset Q => Profiles C) (fun p J _ => colouredPatternLabels qType P F p J)
  refine ⟨labels, ?_⟩
  intro i E hE
  obtain ⟨e, E₀, hE₀, heq⟩ := (TypedPattern.mem_graph_iff
    Fintype.card_pos b type hb (colouredPatternGraph qType P F) E).mp hE
  rw [← heq]
  apply colouredPattern_image_edge (colouredPattern_valid qType P F e.1)
    (TypedPattern.occurrenceEmbedding b type e.1 e.2.1 e.2.2.val) (fun _ => rfl)
    _ i E₀ hE₀
  intro J hJ
  exact eq_of_heq (hlabels e J hJ)

/-- Full coloured-pattern version of the product compiler. The same finite
test graph embeds injectively in every tuple of universal realizations. -/
theorem exists_coloured_universal_product_compiler [∀ i J, Nonempty (C i J)]
    (hs : s + 1 ≤ H) (hn : ∀ a, n a ≤ H) :
    ∃ N : ℕ, ∀ (U : I → Type b) [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
      (t : ∀ i, U i → A i) (cells : ∀ i, Finset (U i) → FacePalette.Profile (C i)),
      (∀ i, FacePalette.Universal N (t i) (cells i)) →
      Nonempty (KGraph.Embedding (colouredCompilerGraph qType P F R hs hn)
        (KGraph.pi (fun i => (P i).realizationGraph (t i) (cells i)))) ∧
      (Nonempty (KGraph.JoinPartition F
        (KGraph.pi (fun i => (P i).realizationGraph (t i) (cells i))) R) →
        ∃ χ : Q → Option R, ColouredAdmissible qType P F χ) := by
  obtain ⟨labels, hlabels⟩ := exists_coloured_compiler_labels qType P F R hs hn
  refine ⟨Fintype.card (ColouredCompilerVertex (H := H) qType P F R), ?_⟩
  intro U instFin instDec t cells hU
  obtain ⟨e⟩ := hlabels.embedding_in_universal_product (le_refl _) t cells hU
  refine ⟨⟨e⟩, ?_⟩
  rintro ⟨J⟩
  exact colouredCompiler_forces_admissible qType P F R hs hn (J.comap e)

end SingletonTransfer.CoreAxis
