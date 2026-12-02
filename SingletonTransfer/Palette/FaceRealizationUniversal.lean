module

public import SingletonTransfer.Palette.CoreFaceRealization
public import SingletonTransfer.Constructions.LinearFaceAssignments
public import Mathlib.Data.Finset.Preimage

/-! # Finite universal realizations obtained by listing all finite face assignments -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open Finset

universe u v w

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v} [∀ J, Fintype (C J)]

abbrev FinitePattern (N : ℕ) :=
  Σ b : Fin (N + 1), (Fin b.val → A) × (Finset (Fin b.val) → Profile C)

abbrev UniversalVertex (N : ℕ) := Σ p : FinitePattern (C := C) N, Fin p.1.val

def universalType (N : ℕ) (v : UniversalVertex (C := C) N) : A := v.1.2.1 v.2

def blockEmbedding {N : ℕ} (p : FinitePattern (C := C) N) : Fin p.1.val ↪ UniversalVertex (C := C) N where
  toFun v := ⟨p, v⟩
  inj' := by intro x y h; exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq

def blockSupport {N : ℕ} (p : FinitePattern (C := C) N) : Finset (UniversalVertex (C := C) N) :=
  univ.map (blockEmbedding p)

omit [Fintype A] [DecidableEq A] [∀ J, Fintype (C J)] in
theorem blockSupport_disjoint {N : ℕ} (p q : FinitePattern (C := C) N) (hpq : p ≠ q) :
    Disjoint (blockSupport p) (blockSupport q) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, _, ha⟩ := mem_map.mp hx
  obtain ⟨b, _, hb⟩ := mem_map.mp hy
  exact hpq (congrArg Sigma.fst (ha.trans hb.symm))

def blockPull {N : ℕ} (p : FinitePattern (C := C) N)
    (S : Finset (UniversalVertex (C := C) N)) : Finset (Fin p.1.val) :=
  S.preimage (blockEmbedding p) (blockEmbedding p).injective.injOn

omit [∀ J, Fintype (C J)] in
theorem blockPull_image {N : ℕ} (p : FinitePattern (C := C) N) (S : Finset (Fin p.1.val)) :
    blockPull p (S.image (blockEmbedding p)) = S := by
  ext x
  simp only [blockPull, mem_preimage, mem_image]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact (blockEmbedding p).injective hyx ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

def Universal {U : Type w} [Fintype U] [DecidableEq U]
    (N : ℕ) (type : U → A) (labels : Finset U → Profile C) : Prop :=
  ∀ b : ℕ, b ≤ N → ∀ (t : Fin b → A) (cells : Finset (Fin b) → Profile C),
    ∃ f : Fin b ↪ U, (∀ v, type (f v) = t v) ∧
      ∀ S : Finset (Fin b), 2 ≤ S.card → labels (S.image f) = cells S

theorem exists_universal_labels [∀ J, Nonempty (C J)] (N : ℕ) :
    ∃ labels : Finset (UniversalVertex (C := C) N) → Profile C,
      Universal N (universalType N) labels := by
  classical
  have hlinear (p q : FinitePattern (C := C) N) (hpq : p ≠ q) :
      ((blockSupport p) ∩ blockSupport q).card ≤ 1 := by
    rw [disjoint_iff_inter_eq_empty.mp (blockSupport_disjoint p q hpq), card_empty]
    omega
  obtain ⟨labels, hlabels⟩ := LinearFaceAssignments.exists_global_assignment
    (blockSupport (C := C) (N := N)) hlinear (fun _ => Profile C)
    (fun p S _ _ => p.2.2 (blockPull p S))
  refine ⟨labels, ?_⟩
  intro b hb t cells
  let p : FinitePattern (C := C) N := ⟨⟨b, by omega⟩, t, cells⟩
  refine ⟨blockEmbedding p, fun _ => rfl, ?_⟩
  intro S hS
  have hsub : S.image (blockEmbedding p) ⊆ blockSupport p := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := mem_image.mp hv
    exact mem_map.mpr ⟨x, mem_univ _, rfl⟩
  have hc : 2 ≤ (S.image (blockEmbedding p)).card := by
    rw [card_image_of_injective _ (blockEmbedding p).injective]
    exact hS
  rw [hlabels p _ hsub hc, blockPull_image]

end SingletonTransfer.FacePalette
