module

public import SingletonTransfer.Structure.NearExtremal
public import SingletonTransfer.Structure.EditDistance

/-! The hom-free cleanup has vanishing actual normalized edit distance. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Filter
open scoped Topology symmDiff

attribute [local instance] Classical.propDecidable

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem labeledEditDistance_eq_deletion {n : ℕ} (G B : KGraph k (Fin n))
    (hB : B.edges ⊆ G.edges) :
    labeledEditDistance G B =
      (k.factorial : ℝ) * ((G.edges \ B.edges).card : ℝ) / (n : ℝ)^k := by
  have he : G.edges ∆ B.edges = G.edges \ B.edges := by
    ext e
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h₁, h₂⟩)
      · exact h
      · exact (h₂ (hB h₁)).elim
    · exact Or.inl
  simp only [labeledEditDistance, editScale, edgeDisagreement, he, Fintype.card_fin]
  ring

theorem tendsto_editDistance_homFreeCore (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) (n : ℕ → ℕ)
    (G : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : Tendsto n atTop atTop) (hG : ∀ j, FreeFamily F (G j)) :
    Tendsto (fun j => editDistance (G j) (homFreeCore F hF (G j))) atTop (nhds 0) := by
  have ht := (tendsto_homFreeCore_deletion F hk hF n G hn hG).const_mul
    (k.factorial : ℝ)
  have he (j : ℕ) := labeledEditDistance_eq_deletion (G j) (homFreeCore F hF (G j))
    (homFreeCore_spec F hF (G j)).1
  have hl : Tendsto (fun j => labeledEditDistance (G j) (homFreeCore F hF (G j)))
      atTop (nhds 0) := by
    simpa only [he, mul_div_assoc, mul_zero] using ht
  exact squeeze_zero (fun j => editDistance_nonneg _ _)
    (fun j => editDistance_le_labeled _ _) hl

end SingletonTransfer.KGraph
