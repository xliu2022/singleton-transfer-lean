module

public import SingletonTransfer.Reduced.RoundIteration
public import SingletonTransfer.Reduced.RoundConclusion

/-!
# Density-preserving contraction of finite reduced hypergraphs

For fixed `k` and positive error `ε`, the class size is fixed before the
desired number of surviving indices. Successive simultaneous sampling uses
`r` rounds of `t` labelled samples, and their concatenation has size `r*t`.
The samples may repeat original vertices; projection preserves forbidden
reduced embeddings.

This proves the finite contraction step in LSWZ Lemma 2.6. The full profile
family is used in the sampling budget, which enlarges the sufficient sample
length while keeping it independent of the final index-set size.
-/

@[expose] public section

namespace SingletonTransfer.ReducedGraph

universe u

open Reduced.Sampling

/-- Contraction inside an arbitrary ambient set. The output classes all
have the same size `s`, chosen using only `k` and `ε`. -/
theorem exists_contraction_subset {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ∀ m, k ≤ m →
      ∃ N₀ : ℕ, ∀ (I : Type u) [LinearOrder I] (Q : Finset I), N₀ ≤ Q.card →
        ∀ (R : ReducedGraph k I) (d : ℝ), R.UniformDense d →
          ∃ f : Fin m ↪o I, (∀ x, f x ∈ Q) ∧
            ∃ σ : ∀ X, Fin s → Fin (R.size X),
              ReducedConstituents.UniformDense
                (fun e => R.sampledConstituents σ (Face.map f.toEmbedding e)) (d - ε) := by
  have hkpos : 0 < k := by omega
  have hδ : 0 < ε / (2 * (k : ℝ)) :=
    div_pos hε (mul_pos (by norm_num) (Nat.cast_pos.mpr hkpos))
  obtain ⟨r, hr, hcollision⟩ := exists_round_count k hε
  obtain ⟨t, ht, hbudget⟩ := exists_sample_length hkpos (pow_pos hr k) hδ
  refine ⟨r * t, Nat.mul_pos hr ht, ?_⟩
  intro m hkm
  obtain ⟨N₀, hN₀⟩ := exists_rounds_subset hk hr ht hδ.le hbudget r le_rfl m hkm
  refine ⟨N₀, ?_⟩
  intro I _ Q hQ R d hR
  obtain ⟨M, hMQ, hM, σ, hσ⟩ := hN₀ I Q hQ R d hR
  have hkM : k ≤ M.card := by rw [hM]; exact hkm
  obtain ⟨e, _, he⟩ := Finset.exists_subset_card_eq hkM
  have hd : d ≤ 1 := hR.le_one ⟨e, he⟩
  refine ⟨M.orderEmbOfFin hM, fun x => hMQ (M.orderEmbOfFin_mem hM x),
    R.concatenateRounds σ r, ?_⟩
  exact (ofConstituents_uniformDense_iff _ _ _).mp
    (hσ.concatenated_uniformDense hkpos hr ht hd hε.le hcollision hM)

/-- Every sufficiently large reduced graph has a density-preserving
contraction with a common class size independent of the target index size. -/
theorem exists_contraction {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ∀ m, k ≤ m →
      ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
        ∀ (R : ReducedGraph k (Fin n)) (d : ℝ), R.UniformDense d →
          ∃ f : Fin m ↪o Fin n, ∃ σ : ∀ X, Fin s → Fin (R.size X),
            ReducedConstituents.UniformDense
              (fun e => R.sampledConstituents σ (Face.map f.toEmbedding e)) (d - ε) := by
  obtain ⟨s, hs, hcontract⟩ := exists_contraction_subset.{0} hk hε
  refine ⟨s, hs, ?_⟩
  intro m hkm
  obtain ⟨N₀, hN₀⟩ := hcontract m hkm
  refine ⟨N₀, ?_⟩
  intro n hn R d hR
  obtain ⟨f, _, σ, hσ⟩ := hN₀ (Fin n) Finset.univ (by simpa using hn) R d hR
  exact ⟨f, σ, hσ⟩

end SingletonTransfer.ReducedGraph
