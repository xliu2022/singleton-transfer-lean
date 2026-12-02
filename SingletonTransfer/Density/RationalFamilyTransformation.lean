module

public import SingletonTransfer.Constructions.FiniteEdgeFamilyInput
public import SingletonTransfer.Density.IteratedMixedTree
public import SingletonTransfer.Density.TestPadding

/-!
# The complete simultaneous rational finite-family transformation

Arbitrary input orders are normalized by adding actual isolated vertices.
The same computable iterated family works for every one-free-coordinate
test system, and every output excludes the original family's join class.
-/

@[expose] public section

namespace SingletonTransfer

open KGraph TestDensity

universe u v

namespace FiniteEdgeFamily

variable {k m f : ℕ} {ι : Type u} {C : ι → Type v} [∀ i, Fintype (C i)]

theorem density_pack (F : ∀ i, KGraph k (C i)) (ei : ι ≃ Fin m)
    (ev : ∀ i, C i ↪ Fin f) (hm : 0 < m) (hf : 0 < f)
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem k) :
    density (pack F ei ev hm hf hF).graph S = density F S := by
  exact (density_reindex_eq (fun i => (F i).pad (ev i)) ei.symm ei.symm.surjective S).trans
    (density_pad_eq F ev S)

omit [∀ i, Fintype (C i)] in
theorem no_joinPartition_pack_zero (F : ∀ i, KGraph k (C i)) (ei : ι ≃ Fin m)
    (ev : ∀ i, C i ↪ Fin f) (hm : 0 < m) (hf : 0 < f)
    (hF : ∀ i, (F i).edges.Nonempty) :
    ∀ j, ¬ Nonempty (JoinPartition F ((pack F ei ev hm hf hF).graph j) (Fin 0)) := by
  intro j hP
  obtain ⟨P⟩ := hP
  exact P.impossible_with_empty_colors ((F (ei.symm j)).padEmbedding (ev (ei.symm j)))

end FiniteEdgeFamily

namespace MixedTree

variable {s m f : ℕ} {ι : Type u} {C : ι → Type v} [∀ i, Fintype (C i)]

theorem packed_iterate_properties (F : ∀ i, KGraph (s + 1) (C i))
    (ei : ι ≃ Fin m) (ev : ∀ i, C i ↪ Fin f) (hm : 0 < m) (hf : 0 < f)
    (hF : ∀ i, (F i).edges.Nonempty) (hs : 2 ≤ s) (q : ℕ) :
    let A := iterate (FiniteEdgeFamily.pack F ei ev hm hf hF) (by omega) q
    (∀ S : TestSystem (s + 1), (S.biUnion id).card = s →
      density A.graph S = psi q (density F S)) ∧
    (∀ i : Fin A.size, ¬ Nonempty (JoinPartition F (A.graph i) (Fin q))) := by
  dsimp only
  constructor
  · intro S hS
    rw [density_iterate _ hs q S hS, FiniteEdgeFamily.density_pack]
  · exact no_joinPartition_iterate_of_base F _ (by omega)
      (FiniteEdgeFamily.no_joinPartition_pack_zero F ei ev hm hf hF) q

/-- A single computable output family is fixed before every test system.
Input graph orders may vary, and every isolate is included in the construction. -/
theorem ordinal_iterate_properties {m : ℕ} (h : Fin m → ℕ)
    (F : ∀ i, KGraph (s + 1) (Fin (h i))) (hm : 0 < m)
    (hF : ∀ i, (F i).edges.Nonempty) (hs : 2 ≤ s) (q : ℕ) :
    let A := iterate (FiniteEdgeFamily.ofOrdinalFamily h F hm hF) (by omega) q
    (∀ S : TestSystem (s + 1), (S.biUnion id).card = s →
      density A.graph S = psi q (density F S)) ∧
    (∀ i : Fin A.size, ¬ Nonempty (JoinPartition F (A.graph i) (Fin q))) :=
  packed_iterate_properties F (Equiv.refl (Fin m))
    (fun i => Fin.castLEEmb (FiniteEdgeFamily.le_commonOrder h i)) hm
    (FiniteEdgeFamily.commonOrder_pos h) hF hs q

end MixedTree

end SingletonTransfer
