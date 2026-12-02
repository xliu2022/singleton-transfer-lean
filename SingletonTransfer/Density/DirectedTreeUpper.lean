module

public import SingletonTransfer.Constructions.DirectedTreeEmbedding
public import SingletonTransfer.Density.DirectedLargeSubsets
public import SingletonTransfer.Palette.DirectedPairs
public import SingletonTransfer.Transforms.PsiOneStepMargins

/-! A density above the one-step rational value forces an actual directed tree. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.DirectedTree

open Palette DirectedDensity

universe u
variable {f : ℕ} {ι : Type u}

theorem exists_forcing_above_psi_one (F : ι → Palette 3 (Fin f))
    (hF : ∀ i, (F i).tuples.Nonempty) {d : ℝ}
    (hd : psi 1 (density F) < d) (hd1 : d < 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ G : Palette 3 (Fin n),
      G.Rainbow → G.HasMinCodegree (d*n) →
        ∃ σ : Component f → ι, Nonempty (Embedding (relation F σ) G) := by
  classical
  have hαle := density_le_one hF
  have hα : density F < 1 := by
    by_contra h
    have heq : density F = 1 := le_antisymm hαle (le_of_not_gt h)
    rw [heq,psi_one] at hd
    linarith only [hd,hd1]
  obtain ⟨c,a,w₀,hw₀,hwc,hcd,_,hαa,ha1,hmargin⟩ :=
    exists_psi_one_step_margins hα hd hd1
  have hwd : w₀ < d := hwc.trans hcd
  obtain ⟨N₀,hN₀,hsubsets⟩ := exists_large_subset_forcing F hF hαa ha1.le hw₀ hmargin.le
  let M := 2*f+f*f*f
  obtain ⟨N₁,hN₁⟩ := exists_nat_gt ((M : ℝ)/(d-w₀)+1)
  refine ⟨max N₀ N₁,hN₀.trans_le (le_max_left _ _),?_⟩
  intro n hn G hR hG
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  have hspace : (M : ℝ) < (d-w₀)*n := by
    have hnR : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr hn₁
    have hratio : (M : ℝ)/(d-w₀) < n := by linarith only [hN₁,hnR]
    have h := (div_lt_iff₀ (sub_pos.mpr hwd)).mp hratio
    simpa only [mul_comm] using h
  have hforce (S : Finset (Fin n)) (hS : w₀*n ≤ (S.card : ℝ)) :
      ∃ i, Nonempty (Embedding (F i) (G.induce S)) :=
    hsubsets (Fin n) G (by simpa only [Fintype.card_fin] using hn₀) hR
      (by simpa only [Fintype.card_fin] using hG) S
      (by simpa only [Fintype.card_fin] using hS)
  obtain ⟨roots,_,hroots⟩ := exists_disjoint_family_embeddings F G (Fin 2)
    (fun _ _ => True) (by
      intro b D hD
      let S := Finset.univ \ D
      have hD' : (D.card : ℝ) ≤ M := by
        have hDsmall : D.card ≤ 2*f := by simpa only [Fintype.card_fin] using hD
        have hbound : D.card ≤ M := hDsmall.trans (by dsimp [M]; omega)
        exact_mod_cast hbound
      have hdel : (n : ℝ) ≤ S.card+D.card := by
        have h := Finset.card_le_card_sdiff_add_card (s := (Finset.univ : Finset (Fin n))) (t := D)
        simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr h
      have hnnonneg := mul_nonneg (sub_nonneg.mpr hd1.le) (Nat.cast_nonneg n (α := ℝ))
      have hS : w₀*n ≤ (S.card : ℝ) := by nlinarith only [hD',hdel,hspace,hnnonneg]
      obtain ⟨i,⟨e⟩⟩ := hforce S hS
      refine ⟨⟨i,(induceEmbedding G S).comp e⟩,trivial,?_⟩
      intro v
      exact (Finset.mem_sdiff.mp (e v).property).2)
  apply exists_embedding_of_roots F G roots hroots
  intro p D hD
  let used := rootImage F G roots ∪ D
  let S := G.directedNeighbors ((roots 0).2 p.1) ((roots 1).2 p.2) \ used
  have hxy : (roots 0).2 p.1 ≠ (roots 1).2 p.2 := by
    intro he
    have h := congrArg Prod.fst (hroots (a₁ := (0,p.1)) (a₂ := (1,p.2)) he)
    exact (by decide : (0 : Fin 2) ≠ 1) h
  have hneigh := hG.directedNeighbors hxy
  have hrootcard : (rootImage F G roots).card ≤ 2*f := by
    have h := Finset.card_image_le (s := Finset.univ)
      (f := fun p : Fin 2 × Fin f => (roots p.1).2 p.2)
    simpa only [rootImage,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using h
  have hused : used.card ≤ M := by
    have h := Finset.card_union_le (rootImage F G roots) D
    dsimp [used,M]
    omega
  have hdel : ((G.directedNeighbors ((roots 0).2 p.1) ((roots 1).2 p.2)).card : ℝ) ≤
      S.card+used.card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
      (s := G.directedNeighbors ((roots 0).2 p.1) ((roots 1).2 p.2)) (t := used)
  have husedR : (used.card : ℝ) ≤ M := Nat.cast_le.mpr hused
  have hS : w₀*n ≤ (S.card : ℝ) := by linarith only [hneigh,hdel,husedR,hspace]
  obtain ⟨i,⟨e⟩⟩ := hforce S hS
  refine ⟨⟨i,(induceEmbedding G S).comp e⟩,?_,?_,?_⟩
  · intro v hv
    exact (Finset.mem_sdiff.mp (e v).property).2 (Finset.mem_union_left _ hv)
  · intro v
    exact (mem_directedNeighbors _ _ _ _).mp (Finset.mem_sdiff.mp (e v).property).1
  · intro v hv
    exact (Finset.mem_sdiff.mp (e v).property).2 (Finset.mem_union_right _ hv)

end SingletonTransfer.DirectedTree
