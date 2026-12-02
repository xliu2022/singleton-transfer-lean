module

public import SingletonTransfer.Constructions.MixedTree
public import SingletonTransfer.Constructions.FamilyJoinColors

/-!
# Every mixed tree is an actual join obstruction

The proof uses one vertex of a specified independent color in each root
block.  A large-box hit makes a monochromatic transversal, and its spokes
exclude that color from the entire child copy.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.MixedTree

open KGraph

universe u v w z

variable {s n f L : ℕ} {ι : Type u} {κ : Type v} {C : ι → Type w}
  (R : Finset (Fin s → Fin n))
  (F : κ → KGraph (s + 1) (Fin f))
  (e : Fin L × Fin f ≃ Fin n) (σ : ComponentIndex s L R → κ)
  (Base : ∀ i, KGraph (s + 1) (C i))

theorem no_joinPartition_of_previous {A : Type z} [Nonempty A]
    (hR : LinearBoxHitter.IsHitter f R)
    (hout : ∀ i (a : A),
      ¬ Nonempty (JoinPartition Base (F i) {b : A // b ≠ a})) :
    ¬ Nonempty (JoinPartition Base (graph R F e σ) A) := by
  classical
  rintro ⟨P⟩
  let a : A := Classical.choice inferInstance
  have hroot (b : RootIndex s L) : ∃ v : Fin f,
      P.color (rootMap R e b v) = some a := by
    by_contra h
    have hav : ∀ v : Fin f, P.color (rootMap R e b v) ≠ some a := by
      simpa using h
    exact hout (σ (Sum.inl b)) a
      ⟨(P.comap (rootEmbedding R F e σ b)).eraseColor a hav⟩
  choose v hv using hroot
  let Z : Fin s → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j => P.color (Sum.inl (i, j)) = some a
  have hZ (i : Fin s) : n ≤ f * (Z i).card := by
    let j : Fin L → Fin n := fun l => e (l, v (i, l))
    have hj : Function.Injective j := by
      intro l l' h
      exact congrArg Prod.fst (e.injective h)
    have hsub : Finset.univ.image j ⊆ Z i := by
      intro t ht
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv (i, l)⟩
    have hcard : L ≤ (Z i).card := by
      have hh := Finset.card_le_card hsub
      simpa [Finset.card_image_of_injective _ hj] using hh
    have hn : L * f = n := by simpa using Fintype.card_congr e
    calc
      n = f * L := hn.symm.trans (Nat.mul_comm L f)
      _ ≤ f * (Z i).card := Nat.mul_le_mul_left f hcard
  obtain ⟨x, hx, hxZ⟩ := hR.2 Z hZ
  let xR : R := ⟨x, hx⟩
  have hchild (v : Fin f) : P.color (childMap R xR v) ≠ some a := by
    intro hcolor
    apply P.independent a (spoke R xR v) (spoke_mem R F e σ xR v)
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hcolor
    · obtain ⟨i, rfl⟩ := (mem_rootSupport R xR w).mp hw
      exact (Finset.mem_filter.mp (hxZ i)).2
  exact hout (σ (Sum.inr xR)) a
    ⟨(P.comap (childEmbedding R F e σ xR)).eraseColor a hchild⟩

theorem no_joinPartition_one (hR : LinearBoxHitter.IsHitter f R) :
    ¬ Nonempty (JoinPartition F (graph R F e σ) (Fin 1)) := by
  apply no_joinPartition_of_previous R F e σ F hR
  intro i a hP
  let inst : IsEmpty {b : Fin 1 // b ≠ a} :=
    ⟨fun b => b.property (Subsingleton.elim b.val a)⟩
  obtain ⟨P⟩ := hP
  exact P.impossible_with_empty_colors (Embedding.refl (F i))

theorem no_joinPartition_succ {q : ℕ} (hR : LinearBoxHitter.IsHitter f R)
    (hout : ∀ i, ¬ Nonempty (JoinPartition Base (F i) (Fin q))) :
    ¬ Nonempty (JoinPartition Base (graph R F e σ) (Fin (q + 1))) := by
  apply no_joinPartition_of_previous R F e σ Base hR
  intro i a hP
  have hcard : Fintype.card {b : Fin (q + 1) // b ≠ a} = q := by
    rw [Fintype.card_subtype_compl]
    simp
  obtain ⟨P⟩ := hP
  exact hout i ⟨P.relabelColors (Fintype.equivFinOfCardEq hcard)⟩

end SingletonTransfer.MixedTree
