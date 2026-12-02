module

public import SingletonTransfer.Cherry.K5LinkPreprocessing
public import SingletonTransfer.Cherry.K5PairTransversals

/-!
# Two disjoint wide holes from an actual wicked pair system

This is Lemma 4.12 of Berger--Piga--Reiher--Rödl--Schacht.
Completion density supplies actual inhabited transversals. Three ordered
blocks and the proved simultaneous link preprocessing then supply two
disjoint holes. All thresholds precede the alphabet and probability law.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset WeightedKernel K5Averaging Palette

universe u v
attribute [local instance] Classical.propDecidable

theorem CompletionDense.le_one_of_three {I : Type u} [LinearOrder I]
    {X : Type v} [Fintype X] {A : PairSystem I X} {μ : X → ℝ} {d : ℝ}
    (h : A.CompletionDense μ d) (hμ : IsProbabilityWeight μ)
    (J : Finset I) (hJ : 3 ≤ J.card) : d ≤ 1 := by
  let g : Fin 3 ↪o I := (Fin.castLEOrderEmb hJ).trans (J.orderEmbOfFin rfl)
  obtain ⟨x, _⟩ := exists_of_event_pos
    (show 0 < event μ (fun _ => True) by simp [event, mean_const hμ])
  exact (h (g 0) (g 1) (g 2) (g.injective.ne (by decide))
    (g.injective.ne (by decide)) (g.injective.ne (by decide)) x x).trans
      (event_le_one hμ _)

theorem exists_ordered_three_blocks (n : ℕ) :
    ∃ K L M : Finset (Fin (3 * n)),
      K.card = n ∧ L.card = n ∧ M.card = n ∧
      (∀ i ∈ K, ∀ j ∈ L, i < j) ∧ (∀ j ∈ L, ∀ k ∈ M, j < k) := by
  let b0 : Fin n ↪ Fin (3 * n) :=
    ⟨fun i => ⟨i.val, by omega⟩, by
      intro i j h
      exact Fin.ext (congrArg (fun z : Fin (3 * n) => z.val) h)⟩
  let b1 : Fin n ↪ Fin (3 * n) :=
    ⟨fun i => ⟨n + i.val, by omega⟩, by
      intro i j h
      apply Fin.ext
      have he := congrArg Fin.val h
      dsimp at he
      omega⟩
  let b2 : Fin n ↪ Fin (3 * n) :=
    ⟨fun i => ⟨2 * n + i.val, by omega⟩, by
      intro i j h
      apply Fin.ext
      have he := congrArg Fin.val h
      dsimp at he
      omega⟩
  refine ⟨univ.map b0, univ.map b1, univ.map b2, by simp, by simp, by simp, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨a, _, rfl⟩ := mem_map.mp hi
    obtain ⟨b, _, rfl⟩ := mem_map.mp hj
    change a.val < n + b.val
    omega
  · intro j hj k hk
    obtain ⟨a, _, rfl⟩ := mem_map.mp hj
    obtain ⟨b, _, rfl⟩ := mem_map.mp hk
    change n + a.val < 2 * n + b.val
    omega

/-- Uniform edge mass is obtained from genuine completion density, and
the sampled transversals are extended to the original index type. -/
theorem exists_inhabited_blocks (n : ℕ) (hn : 0 < n) {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ J : Finset I, N ≤ J.card → A.CompletionDense μ d →
      ∃ K L M : Finset I,
        K ⊆ J ∧ L ⊆ J ∧ M ⊆ J ∧
        K.card = n ∧ L.card = n ∧ M.card = n ∧
        Disjoint K L ∧ Disjoint K M ∧ Disjoint L M ∧
        ∃ Q R S : I → I → X, A.Inhabited K L M Q R S := by
  obtain ⟨m, τ, hτ, hsample⟩ := exists_avoiding_ordered_transversals.{v} (3 * n) (by omega) hd
  refine ⟨m, ?_⟩
  intro I instOrder X instFinite A μ hμ J hJ hdense
  let g : Fin m ↪o I := (Fin.castLEOrderEmb hJ).trans (J.orderEmbOfFin rfl)
  have hg (i : Fin m) : g i ∈ J :=
    J.orderEmbOfFin_mem rfl (Fin.castLE hJ i)
  let B : Fin m → Fin m → Fin m → X → X → X → Prop :=
    fun i j k => A.Edge (g i) (g j) (g k)
  have hden : ∀ i j k, i < j → j < k →
      d ≤ mean μ (fun a => mean μ (fun b => event μ (B i j k a b))) := by
    intro i j k hij hjk
    have hinner (a : X) : d ≤ mean μ (fun b => event μ (B i j k a b)) := by
      have h := mean_mono hμ.1 (fun b => hdense (g i) (g j) (g k)
        (g.injective.ne hij.ne) (g.injective.ne (hij.trans hjk).ne)
        (g.injective.ne hjk.ne) a b)
      simpa only [mean_const hμ] using h
    simpa only [mean_const hμ] using mean_mono hμ.1 hinner
  have hbad : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k →
      mean μ (fun _ => event μ (fun _ : X => False)) ≤ τ := by
    intro i j k hij hik hjk
    simpa only [event, ite_false, mean_const hμ] using hτ.le
  obtain ⟨f, T, _, hinh, _⟩ :=
    hsample X μ hμ B (fun _ _ _ _ _ => False) hden hbad
  let e : Fin (3 * n) ↪o I := f.trans g
  let : Nonempty (Fin (3 * n)) := ⟨⟨0, by omega⟩⟩
  let inv : I → Fin (3 * n) := Function.invFun e
  have hinv (i : Fin (3 * n)) : inv (e i) = i := Function.leftInverse_invFun e.injective i
  let U (s : Fin 3) (i j : I) := T s (f (inv i)) (f (inv j))
  obtain ⟨K₀, L₀, M₀, hcK, hcL, hcM, hKL, hLM⟩ := exists_ordered_three_blocks n
  let K := K₀.map e.toEmbedding
  let L := L₀.map e.toEmbedding
  let M := M₀.map e.toEmbedding
  have hsub (H : Finset (Fin (3 * n))) : H.map e.toEmbedding ⊆ J := by
    intro i hi
    obtain ⟨a, _, rfl⟩ := mem_map.mp hi
    exact hg (f a)
  have hKL' : ∀ i ∈ K, ∀ j ∈ L, i < j := by
    intro i hi j hj
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hj
    exact e.strictMono (hKL a ha b hb)
  have hLM' : ∀ j ∈ L, ∀ k ∈ M, j < k := by
    intro j hj k hk
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hj
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hk
    exact e.strictMono (hLM a ha b hb)
  obtain ⟨l, hl⟩ := card_pos.mp (show 0 < L.card by simpa only [L, card_map, hcL] using hn)
  refine ⟨K, L, M, hsub _, hsub _, hsub _, ?_, ?_, ?_, ?_, ?_, ?_, U 2, U 1, U 0, ?_⟩
  · simpa only [K, card_map] using hcK
  · simpa only [L, card_map] using hcL
  · simpa only [M, card_map] using hcM
  · exact disjoint_left.mpr (fun x hx hy => (lt_irrefl x) (hKL' x hx x hy))
  · exact disjoint_left.mpr (fun x hx hy =>
      (lt_irrefl x) ((hKL' x hx l hl).trans (hLM' l hl x hy)))
  · exact disjoint_left.mpr (fun x hx hy => (lt_irrefl x) (hLM' x hx x hy))
  · intro i hi j hj k hk
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hj
    obtain ⟨c, hc, rfl⟩ := mem_map.mp hk
    change A.Edge (e a) (e b) (e c) (U 2 (e a) (e b)) (U 1 (e a) (e c)) (U 0 (e b) (e c))
    dsimp only [U]
    rw [hinv a, hinv b, hinv c]
    exact hinh a b c (hKL a ha b hb) (hLM b hb c hc)

/-- Every sufficiently large wicked system contains two genuinely
disjoint wide holes on any prescribed finite number of its indices. -/
theorem exists_two_disjoint_holes (t : ℕ) {ε error : ℝ}
    (hε : 0 < ε) (herror : 0 < error) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ J : Finset I, N ≤ J.card → A.Wicked μ ε →
      ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧
        ∃ Φ Ψ : PairSet I X,
          A.Hole μ K Φ error (1 / 3 + ε) ∧
          A.Hole μ K Ψ error (1 / 3 + ε) ∧ DisjointAt μ K Φ Ψ ε := by
  by_cases hd : 1 / 3 + ε ≤ 1
  · let s := max 1 t
    have hs : 0 < s := by omega
    obtain ⟨N₀, hpre⟩ := exists_preprocessed_links.{u,v} s hε (by linarith) hd herror
    let n := max 1 N₀
    have hn : 0 < n := by omega
    obtain ⟨N, hblocks⟩ := exists_inhabited_blocks.{u,v} n hn (show 0 < 1 / 3 + ε by linarith)
    refine ⟨N, ?_⟩
    intro I instOrder X instFinite A μ hμ J hJ hwicked
    obtain ⟨K₀, L₀, M₀, hK₀, hL₀, hM₀, hcK₀, hcL₀, hcM₀,
      hKL₀, hKM₀, hLM₀, Q, R, S, hinh⟩ := hblocks I X A μ hμ J hJ hwicked.1
    obtain ⟨K, L, M, hK, hL, hM, hcK, hcL, hcM, hholes, hclass⟩ :=
      hpre I X A μ hμ K₀ L₀ M₀ Q R S (by rw [hcK₀]; exact Nat.le_max_right _ _)
        (by rw [hcL₀]; exact Nat.le_max_right _ _)
        (by rw [hcM₀]; exact Nat.le_max_right _ _) hKL₀ hKM₀ hLM₀
        hinh hwicked.1 hwicked.2
    obtain ⟨k, hk⟩ := card_pos.mp (show 0 < K.card by omega)
    obtain ⟨l, hl⟩ := card_pos.mp (show 0 < L.card by omega)
    obtain ⟨m, hm⟩ := card_pos.mp (show 0 < M.card by omega)
    have hfinish (H : Finset I) (hHJ : H ⊆ J) (hcH : H.card = s)
        (Φ Ψ : PairSet I X) (hΦ : A.Hole μ H Φ error (1 / 3 + ε))
        (hΨ : A.Hole μ H Ψ error (1 / 3 + ε)) (hdis : DisjointAt μ H Φ Ψ ε) :
        ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧
          ∃ Φ Ψ : PairSet I X, A.Hole μ K Φ error (1 / 3 + ε) ∧
            A.Hole μ K Ψ error (1 / 3 + ε) ∧ DisjointAt μ K Φ Ψ ε := by
      obtain ⟨K', hK', hcK'⟩ := exists_subset_card_eq (show t ≤ H.card by rw [hcH]; omega)
      exact ⟨K', hK'.trans hHJ, hcK', Φ, Ψ,
        hΦ.restrict hK', hΨ.restrict hK', hdis.restrict hK'⟩
    rcases hclass.2.2.2 with h | h | h
    · exact hfinish K (hK.trans hK₀) hcK (A.link Q l) (A.link R m)
        (hholes.1 l hl) (hholes.2.2.1 m hm) (h.1 l hl m hm)
    · exact hfinish K (hK.trans hK₀) hcK (A.link Q l) (A.link R m)
        (hholes.1 l hl) (hholes.2.2.1 m hm) (h.1 l hl m hm)
    · exact hfinish L (hL.trans hL₀) hcL (A.link (fun i j => Q j i) k) (A.link S m)
        (hholes.2.1 k hk) (hholes.2.2.2.2.1 m hm) (h.1 k hk m hm)
  · refine ⟨3, ?_⟩
    intro I instOrder X instFinite A μ hμ J hJ hwicked
    exact (hd (hwicked.1.le_one_of_three hμ J hJ)).elim

end SingletonTransfer.Cherry.PairSystem
