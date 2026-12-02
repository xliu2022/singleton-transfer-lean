module

public import SingletonTransfer.Constructions.TypedPatternLinearity
public import SingletonTransfer.Constructions.LinearFaceAssignments
public import Mathlib.Data.Finset.Preimage

/-!
# Consistent higher-face labels on the actual typed-pattern graph

The alphabets may depend on the image of the types. No compatibility between
the given pattern profiles is assumed: the tagged supports are linear, so
every face of size at least two occurs in at most one pattern copy.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TypedPattern

open Finset

universe u v w

variable {Q : Type u} {P : Type v} [Fintype Q] [DecidableEq Q]
  [Fintype P] {H q : ℕ}

def occurrenceEmbedding (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (p : P) (s : SlotAssignment (type p) H q) (r : Row Q P H q) :
    Fin (b p) ↪ Vertex Q P H q :=
  ⟨occurrenceVertex b type p s r, occurrenceVertex_injective b type p s r⟩

def pullFace (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (p : P) (s : SlotAssignment (type p) H q) (r : Row Q P H q)
    (F : Finset (Vertex Q P H q)) : Finset (Fin (b p)) :=
  F.preimage (occurrenceVertex b type p s r)
    (occurrenceVertex_injective b type p s r).injOn

theorem pullFace_image (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (p : P) (s : SlotAssignment (type p) H q) (r : Row Q P H q)
    (J : Finset (Fin (b p))) :
    pullFace b type p s r (J.image (occurrenceVertex b type p s r)) = J := by
  ext i
  simp only [pullFace, mem_preimage, mem_image]
  constructor
  · rintro ⟨j, hj, hji⟩
    exact occurrenceVertex_injective b type p s r hji ▸ hj
  · intro hi
    exact ⟨i, hi, rfl⟩

theorem image_pullFace (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (p : P) (s : SlotAssignment (type p) H q) (r : Row Q P H q)
    (F : Finset (Vertex Q P H q)) (hF : F ⊆ occurrenceSupport b type p s r) :
    (pullFace b type p s r F).image (occurrenceVertex b type p s r) = F := by
  ext v
  constructor
  · rintro hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact mem_preimage.mp hi
  · intro hv
    obtain ⟨i, rfl⟩ := (FiniteCSP.System.mem_support _ _).mp (hF hv)
    exact mem_image.mpr ⟨i, mem_preimage.mpr hv, rfl⟩

theorem card_pullFace (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (p : P) (s : SlotAssignment (type p) H q) (r : Row Q P H q)
    (F : Finset (Vertex Q P H q)) (hF : F ⊆ occurrenceSupport b type p s r) :
    (pullFace b type p s r F).card = F.card := by
  calc
    _ = ((pullFace b type p s r F).image (occurrenceVertex b type p s r)).card :=
      (card_image_of_injective _ (occurrenceVertex_injective b type p s r)).symm
    _ = F.card := congrArg Finset.card (image_pullFace b type p s r F hF)

theorem type_pullFace (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (p : P) (s : SlotAssignment (type p) H q) (r : Row Q P H q)
    (F : Finset (Vertex Q P H q)) (hF : F ⊆ occurrenceSupport b type p s r) :
    (pullFace b type p s r F).image (type p) = F.image Prod.fst := by
  conv_rhs => rw [← image_pullFace b type p s r F hF]
  rw [image_image]
  rfl

def occurrenceCells (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (D : Finset Q → Type w)
    (cells : ∀ p (J : Finset (Fin (b p))), 2 ≤ J.card → D (J.image (type p)))
    (p : P) (s : SlotAssignment (type p) H q) (r : Row Q P H q)
    (F : Finset (Vertex Q P H q)) (hF : F ⊆ occurrenceSupport b type p s r)
    (hc : 2 ≤ F.card) : D (F.image Prod.fst) :=
  (type_pullFace b type p s r F hF) ▸
    cells p (pullFace b type p s r F) (by rwa [card_pullFace b type p s r F hF])

theorem occurrenceCells_image (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (D : Finset Q → Type w)
    (cells : ∀ p (J : Finset (Fin (b p))), 2 ≤ J.card → D (J.image (type p)))
    (p : P) (s : SlotAssignment (type p) H q) (r : Row Q P H q)
    (J : Finset (Fin (b p))) (hJ : 2 ≤ J.card)
    (hF : J.image (occurrenceVertex b type p s r) ⊆ occurrenceSupport b type p s r)
    (hc : 2 ≤ (J.image (occurrenceVertex b type p s r)).card) :
    HEq (occurrenceCells b type D cells p s r _ hF hc) (cells p J hJ) := by
  unfold occurrenceCells
  apply HEq.trans (eqRec_heq _ _)
  have hcongr (J₁ J₂ : Finset (Fin (b p))) (h : J₁ = J₂)
      (h₁ : 2 ≤ J₁.card) (h₂ : 2 ≤ J₂.card) : HEq (cells p J₁ h₁) (cells p J₂ h₂) := by
    subst J₂
    rfl
  exact hcongr _ _ (pullFace_image b type p s r J) _ _

/-- Every prescribed pattern profile is present on each of its actual
copies in one common assignment of all higher-face labels. -/
theorem exists_consistent_face_labels (hq : 0 < q)
    (b : P → ℕ) (type : ∀ p, Fin (b p) → Q) (hb : ∀ p, b p ≤ H)
    (D : Finset Q → Type w) [∀ J, Nonempty (D J)]
    (cells : ∀ p (J : Finset (Fin (b p))), 2 ≤ J.card → D (J.image (type p))) :
    ∃ labels : ∀ F : Finset (Vertex Q P H q), D (F.image Prod.fst),
      ∀ (e : Occurrence hq b type hb) (J : Finset (Fin (b e.1))) (hJ : 2 ≤ J.card),
        HEq (labels (J.image (occurrenceVertex b type e.1 e.2.1 e.2.2.val)))
          (cells e.1 J hJ) := by
  classical
  obtain ⟨labels, hlabels⟩ := LinearFaceAssignments.exists_global_assignment
    (support hq b type hb) (supports_linear hq b type hb)
    (fun F => D (F.image Prod.fst))
    (fun e F he hc => occurrenceCells b type D cells e.1 e.2.1 e.2.2.val F he hc)
  refine ⟨labels, ?_⟩
  intro e J hJ
  have he : J.image (occurrenceVertex b type e.1 e.2.1 e.2.2.val) ⊆ support hq b type hb e := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact (FiniteCSP.System.mem_support _ _).mpr ⟨i, rfl⟩
  have hc : 2 ≤ (J.image (occurrenceVertex b type e.1 e.2.1 e.2.2.val)).card := by
    rwa [card_image_of_injective _ (occurrenceVertex_injective b type e.1 e.2.1 e.2.2.val)]
  rw [hlabels e _ he hc]
  exact occurrenceCells_image b type D cells e.1 e.2.1 e.2.2.val J hJ he hc

end SingletonTransfer.TypedPattern
