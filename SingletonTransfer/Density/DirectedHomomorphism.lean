module

public import SingletonTransfer.Density.DirectedSupersaturation
public import SingletonTransfer.Density.DirectedMonotonicity
public import SingletonTransfer.Palette.BlowupCopyCounts

/-! Legal directed homomorphisms force actual injective copies above the threshold. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.DirectedDensity

open Palette
open scoped BigOperators

universe u v w z
variable {ι : Type u} [Fintype ι] {h : ι → ℕ}
  {J : Type v} {D : J → Type w} [∀ j, Fintype (D j)]

theorem exists_forcing_of_homs_fin (F : ∀ i, Palette 3 (Fin (h i)))
    (B : ∀ j, Palette 3 (D j)) (hF : ∀ i, (F i).tuples.Nonempty)
    (hR : ∀ i, (F i).Rainbow)
    (hmap : ∀ i, ∃ j, Nonempty (Hom (B j) (F i)))
    {d : ℝ} (hd : density F < d) (hd1 : d ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ G : Palette 3 (Fin n),
      G.HasMinCodegree (d*n) → ∃ j, Nonempty (Embedding (B j) G) := by
  classical
  choose j hj using hmap
  let g : ∀ i, Hom (B (j i)) (F i) := fun i => Classical.choice (hj i)
  let L : ι → ℕ := fun i => max 1 (Fintype.card (D (j i)))
  have hL (i : ι) : 0 < L i := Nat.zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨δ,hδ,N₀,hN₀,hcopies⟩ := exists_supersaturation F hF hd hd1
  have hgrid (i : ι) := exists_blowup_copy_density (F i) (hR i) (L i) (hL i) hδ
  choose ρ hρ Nᵢ hNᵢ hblowup using hgrid
  refine ⟨max N₀ (∑ i, Nᵢ i),hN₀.trans_le (le_max_left _ _),?_⟩
  intro n hn G hG
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := hN₀.trans_le hn₀
  obtain ⟨i,hi⟩ := hcopies n hn₀ G hG
  have hNi : Nᵢ i ≤ n :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans hn)
  have hcount := hblowup i n hNi G (by simpa only [Fintype.card_fin] using hi.le)
  have hpos : 0 < (embeddingFunctions ((F i).blowup (L i)) G).card := by
    exact_mod_cast lt_of_lt_of_le
      (mul_pos (hρ i) (pow_pos (Nat.cast_pos.mpr hnpos) _)) hcount
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hpos
  obtain ⟨e⟩ := (g i).nonempty_embedding_blowup (le_max_right 1 _)
  exact ⟨j i,⟨(embeddingOfMem hf).comp e⟩⟩

theorem exists_forcing_of_homs {C : ι → Type z} [∀ i, Fintype (C i)]
    (F : ∀ i, Palette 3 (C i)) (B : ∀ j, Palette 3 (D j))
    (hF : ∀ i, (F i).tuples.Nonempty) (hR : ∀ i, (F i).Rainbow)
    (hmap : ∀ i, ∃ j, Nonempty (Hom (B j) (F i)))
    {d : ℝ} (hd : density F < d) (hd1 : d ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ G : Palette 3 (Fin n),
      G.HasMinCodegree (d*n) → ∃ j, Nonempty (Embedding (B j) G) := by
  classical
  let e := fun i => Fintype.equivFin (C i)
  let F' := fun i => (F i).image (e i)
  have hd' : density F' < d := by rw [density_image F hF e]; exact hd
  apply exists_forcing_of_homs_fin F' B (fun i => (hF i).image _)
    (fun i => (hR i).image (e i).injective) ?_ hd' hd1
  intro i
  obtain ⟨j,⟨f⟩⟩ := hmap i
  exact ⟨j,⟨(toImage (F i) (e i)).comp f⟩⟩

theorem density_le_of_homs {C : ι → Type z} [∀ i, Fintype (C i)]
    (F : ∀ i, Palette 3 (C i)) (B : ∀ j, Palette 3 (D j))
    (hF : ∀ i, (F i).tuples.Nonempty) (hR : ∀ i, (F i).Rainbow)
    (hB : ∀ j, (B j).tuples.Nonempty)
    (hmap : ∀ i, ∃ j, Nonempty (Hom (B j) (F i))) : density B ≤ density F := by
  apply density_le hB
  intro d hd
  by_contra h
  obtain ⟨N,_,hforce⟩ := exists_forcing_of_homs F B hF hR hmap (lt_of_not_ge h) hd.2.1
  obtain ⟨n,hn,G,_,hfree,hG⟩ := hd.2.2 N
  obtain ⟨j,hj⟩ := hforce n hn G hG
  exact hfree j hj

end SingletonTransfer.DirectedDensity
