module

public import SingletonTransfer.Density.HypergraphSupersaturation
public import SingletonTransfer.Theorems.BlowupSupersaturation

/-!
# Homomorphisms give actual injective density forcing

Supersaturation and the complete-grid count replace every homomorphism
with an injective copy inside a sufficiently large actual blowup.
-/

@[expose] public section

namespace SingletonTransfer.TestDensity

open KGraph
open scoped BigOperators

universe u v w z

variable {k : ℕ} {ι : Type u} [Fintype ι] {h : ι → ℕ}
  {J : Type v} {D : J → Type w} [∀ j, Fintype (D j)]

theorem exists_forcing_of_homs (F : ∀ i, KGraph k (Fin (h i)))
    (B : ∀ j, KGraph k (D j)) (hk : 3 ≤ k) (hF : ∀ i, (F i).edges.Nonempty)
    (hmap : ∀ i, ∃ j, Nonempty (Hom (B j) (F i)))
    (S : TestSystem k) {d : ℝ} (hd : density F S < d) (hd1 : d ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n), G.TestDense S d η →
        ∃ j, Nonempty (Embedding (B j) G) := by
  classical
  choose j hj using hmap
  let g : ∀ i, Hom (B (j i)) (F i) := fun i => Classical.choice (hj i)
  let L : ι → ℕ := fun i => max 1 (Fintype.card (D (j i)))
  have hL (i : ι) : 0 < L i := Nat.zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨η, hη, δ, hδ, N₀, hN₀, hcopies⟩ := exists_supersaturation F hk hF S hd hd1
  have hgrid (i : ι) := exists_blowup_copy_density (F i) (L i) (hL i) hδ
  choose ρ hρ Nᵢ hNᵢ hblowup using hgrid
  refine ⟨η, hη, max N₀ (∑ i, Nᵢ i), hN₀.trans_le (le_max_left _ _), ?_⟩
  intro n hn G hG
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := hN₀.trans_le hn₀
  obtain ⟨i, hi⟩ := hcopies n hn₀ G hG
  have hNi : Nᵢ i ≤ n :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans hn)
  have hcount := hblowup i n hNi G (by simpa only [Fintype.card_fin] using hi.le)
  have hpos : 0 < (embeddingFunctions ((F i).blowup (L i)) G).card := by
    exact_mod_cast lt_of_lt_of_le
      (mul_pos (hρ i) (pow_pos (Nat.cast_pos.mpr hnpos) _)) hcount
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
  obtain ⟨e⟩ := (g i).nonempty_embedding_blowup (le_max_right 1 _)
  exact ⟨j i, ⟨(embeddingOfMem hf).comp e⟩⟩

theorem density_le_of_homs (F : ∀ i, KGraph k (Fin (h i)))
    (B : ∀ j, KGraph k (D j)) (hk : 3 ≤ k) (hF : ∀ i, (F i).edges.Nonempty)
    (hB : ∀ j, (B j).edges.Nonempty)
    (hmap : ∀ i, ∃ j, Nonempty (Hom (B j) (F i))) (S : TestSystem k) :
    density B S ≤ density F S := by
  apply density_le hB
  intro d hd
  by_contra h
  obtain ⟨η, hη, N, _, hforce⟩ := exists_forcing_of_homs F B hk hF hmap S
    (lt_of_not_ge h) hd.2.1
  obtain ⟨n, hn, G, hfree, hG⟩ := hd.2.2 η hη N
  obtain ⟨j, hj⟩ := hforce n hn G hG
  exact hfree j hj

/-- A single graph that maps to every input member has density at most the
whole forbidden family, with isolates and injectivity handled by the proof. -/
theorem singleton_density_le_of_homs (F : ∀ i, KGraph k (Fin (h i)))
    {V : Type z} [Fintype V] (H : KGraph k V)
    (hk : 3 ≤ k) (hF : ∀ i, (F i).edges.Nonempty) (hH : H.edges.Nonempty)
    (hmap : ∀ i, Nonempty (Hom H (F i))) (S : TestSystem k) :
    density (fun _ : Unit => H) S ≤ density F S :=
  density_le_of_homs F (fun _ : Unit => H) hk hF (fun _ => hH)
    (fun i => ⟨(), hmap i⟩) S

theorem density_blowup_eq (F : ∀ i, KGraph k (Fin (h i)))
    (hk : 3 ≤ k) (hF : ∀ i, (F i).edges.Nonempty) (L : ℕ) (hL : 0 < L)
    (S : TestSystem k) : density (fun i => (F i).blowup L) S = density F S := by
  have hedge (i : ι) : ((F i).blowup L).edges.Nonempty := by
    obtain ⟨E, hE⟩ := hF i
    exact ⟨_, ((F i).blowupSection ⟨0, hL⟩).map_edge E hE⟩
  apply le_antisymm
  · exact density_le_of_homs F (fun i => (F i).blowup L) hk hF hedge
      (fun i => ⟨i, ⟨(F i).blowupProjection L⟩⟩) S
  · apply density_le hF
    intro d hd
    apply le_density
    refine ⟨hd.1, hd.2.1, ?_⟩
    intro η hη N
    obtain ⟨n, hn, G, hfree, hG⟩ := hd.2.2 η hη N
    refine ⟨n, hn, G, ?_, hG⟩
    rintro i ⟨g⟩
    exact hfree i ⟨g.comp ((F i).blowupSection ⟨0, hL⟩)⟩

end SingletonTransfer.TestDensity
