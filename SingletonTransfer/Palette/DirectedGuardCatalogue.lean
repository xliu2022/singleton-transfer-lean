module

public import SingletonTransfer.Palette.DirectedGuards
public import SingletonTransfer.Palette.DirectedSelectorScalars
public import SingletonTransfer.Palette.FiniteSearch
public import SingletonTransfer.Palette.EncodedCatalogue
public import SingletonTransfer.Constructions.EffectiveDirectedTree

/-! The finite directed guard catalogue uses only finite relations and rational inequalities. -/

@[expose] public section

namespace SingletonTransfer.Palette.DirectedGuardCatalogue

open TestSystem Finset

abbrev CoreColor (F : FiniteDirectedFamily) (q : ℕ) := Fin F.order × Fin (q.choose 2+1)

abbrev Color (F : FiniteDirectedFamily) (q n : ℕ) := CoreColor F q ⊕ Fin n

def ContainsCore (F : FiniteDirectedFamily) (q n : ℕ) (b : Fin F.size)
    (P : Palette 3 (Color F q n)) : Prop :=
  ∀ t : Fin 3 → CoreColor F q, Prod.fst ∘ t ∈ (F.relation b).tuples →
    Sum.inl ∘ t ∈ P.tuples

instance (F : FiniteDirectedFamily) (q n : ℕ) (b : Fin F.size)
    (P : Palette 3 (Color F q n)) : Decidable (ContainsCore F q n b P) := by
  unfold ContainsCore
  infer_instance

def GuardTest (F : FiniteDirectedFamily) (q n : ℕ) (P : Palette 3 (Color F q n)) : Prop :=
  ∀ f (x : OtherPositions f → Color F q n), Function.Injective x →
    (1-(2 : ℚ)/(2*q+1))*n ≤
      ((univ.filter (fun a : Fin n => completeTuple f x (Sum.inr a) ∈ P.tuples)).card : ℚ)

instance (F : FiniteDirectedFamily) (q n : ℕ) (P : Palette 3 (Color F q n)) :
    Decidable (GuardTest F q n P) := by
  unfold GuardTest
  infer_instance

def Candidate (F : FiniteDirectedFamily) (q n : ℕ) (b : Fin F.size)
    (P : Palette 3 (Color F q n)) : Prop :=
  P.Rainbow ∧ ContainsCore F q n b P ∧ GuardTest F q n P

instance (F : FiniteDirectedFamily) (q n : ℕ) (b : Fin F.size)
    (P : Palette 3 (Color F q n)) : Decidable (Candidate F q n b P) := by
  unfold Candidate
  infer_instance

abbrev Index (F : FiniteDirectedFamily) (q n : ℕ) :=
  Σ b : Fin F.size, {P : Palette 3 (Color F q n) // Candidate F q n b P}

instance (F : FiniteDirectedFamily) (q n : ℕ) : Fintype (Index F q n) := by
  unfold Index
  infer_instance

instance (F : FiniteDirectedFamily) (q n : ℕ) : DecidableEq (Index F q n) := by
  unfold Index
  infer_instance

instance (F : FiniteDirectedFamily) (q n : ℕ) : Encodable (Index F q n) := by
  unfold Index Color CoreColor
  infer_instance

def relation {F : FiniteDirectedFamily} {q n : ℕ} (i : Index F q n) :
    Palette 3 (Color F q n) := i.2.val

theorem relation_rainbow {F : FiniteDirectedFamily} {q n : ℕ} (i : Index F q n) :
    (relation i).Rainbow := i.2.property.1

theorem guardTest_iff {F : FiniteDirectedFamily} {q n : ℕ} (P : Palette 3 (Color F q n)) :
    GuardTest F q n P ↔ P.GuardCompletionAtLeast Sum.inr ((1-directedGuardDeficit q)*n) := by
  constructor
  · intro h f x hx
    have hh := h f x hx
    change (1-2/(2*(q : ℝ)+1))*(n : ℝ) ≤ _
    have hcast := (Rat.cast_le (K := ℝ)).mpr hh
    simp only [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_add,Rat.cast_natCast] at hcast
    convert hcast using 1
    congr 2
    ext a
    simp only [mem_filter,mem_univ,true_and]
  · intro h f x hx
    have hh := h f x hx
    change (1-2/(2*(q : ℝ)+1))*(n : ℝ) ≤ _ at hh
    apply (Rat.cast_le (K := ℝ)).mp
    simp only [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_add,Rat.cast_natCast]
    convert hh using 1
    congr 2
    ext a
    simp only [mem_filter,mem_univ,true_and]

theorem relation_guard {F : FiniteDirectedFamily} {q n : ℕ} (i : Index F q n) :
    (relation i).GuardCompletionAtLeast Sum.inr ((1-directedGuardDeficit q)*n) :=
  (guardTest_iff _).mp i.2.property.2.2

def guardEmbedding (F : FiniteDirectedFamily) (q n : ℕ) : Fin n ↪ Color F q n :=
  ⟨Sum.inr,Sum.inr_injective⟩

def coreEmbedding {F : FiniteDirectedFamily} {q n : ℕ} (i : Index F q n) :
    Embedding ((F.relation i.1).blowup (q.choose 2+1)) (relation i) where
  toFun := Sum.inl
  injective := Sum.inl_injective
  map_tuple := fun t ht => i.2.property.2.1 t (mem_blowup.mp ht)

def product (F : FiniteDirectedFamily) (q n : ℕ) : Palette 3 (Index F q n → Color F q n) :=
  pi relation

theorem relation_has_tuple {F : FiniteDirectedFamily} {q n : ℕ} (i : Index F q n) :
    (relation i).tuples.Nonempty := by
  obtain ⟨t,ht⟩ := F.has_tuple i.1
  let s : Fin 3 → CoreColor F q := fun j => (t j,⟨0,Nat.succ_pos _⟩)
  exact ⟨Sum.inl ∘ s,i.2.property.2.1 s ht⟩

theorem product_has_tuple (F : FiniteDirectedFamily) (q n : ℕ) :
    (product F q n).tuples.Nonempty := by
  classical
  choose t ht using fun i : Index F q n => relation_has_tuple i
  exact ⟨fun j i => t i j,mem_pi.mpr ht⟩

theorem product_rainbow (F : FiniteDirectedFamily) (q n : ℕ) [Nonempty (Index F q n)] :
    (product F q n).Rainbow :=
  rainbow_pi_of_factor relation (Classical.choice inferInstance) (relation_rainbow _)

end SingletonTransfer.Palette.DirectedGuardCatalogue
