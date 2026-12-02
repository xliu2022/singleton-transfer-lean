module

public import SingletonTransfer.Cherry.K5CommonTransversals

/-! Common inhabited transversals on actual subsets of the original indices. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.K5Averaging

open Finset WeightedKernel Palette

universe u v
attribute [local instance] Classical.propDecidable

theorem exists_common_inhabited_sets (r t : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, 0 < N ∧ ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ (K L M : Finset I) (P : Fin r → Finset I),
      N ≤ K.card → N ≤ L.card → N ≤ M.card → (∀ i, N ≤ (P i).card) →
      ∀ B : (Fin r → I) → I → I → I → X → X → X → Prop,
      (∀ x, (∀ a, x a ∈ P a) → ∀ k ∈ K, ∀ l ∈ L, ∀ m ∈ M,
        d ≤ mean μ (fun a => mean μ (fun b => event μ (B x k l m a b)))) →
      ∃ K' L' M' : Finset I, ∃ P' : Fin r → Finset I,
        K' ⊆ K ∧ L' ⊆ L ∧ M' ⊆ M ∧ (∀ a, P' a ⊆ P a) ∧
        K'.card = t ∧ L'.card = t ∧ M'.card = t ∧ (∀ a, (P' a).card = t) ∧
        ∃ Q R S : I → I → X,
          ∀ x, (∀ a, x a ∈ P' a) → ∀ k ∈ K', ∀ l ∈ L', ∀ m ∈ M',
            B x k l m (Q k l) (R k m) (S l m) := by
  obtain ⟨N, hN, hcommon⟩ := exists_common_inhabited_finite.{v} r t hd
  refine ⟨N, hN, ?_⟩
  intro I instOrder X instFinite μ hμ K L M P hK hL hM hP B hB
  let k : Fin N ↪ I := ((Fin.castLEOrderEmb hK).trans (K.orderEmbOfFin rfl)).toEmbedding
  let l : Fin N ↪ I := ((Fin.castLEOrderEmb hL).trans (L.orderEmbOfFin rfl)).toEmbedding
  let m : Fin N ↪ I := ((Fin.castLEOrderEmb hM).trans (M.orderEmbOfFin rfl)).toEmbedding
  let p (a : Fin r) : Fin N ↪ I :=
    ((Fin.castLEOrderEmb (hP a)).trans ((P a).orderEmbOfFin rfl)).toEmbedding
  have hk (a : Fin N) : k a ∈ K := K.orderEmbOfFin_mem rfl (Fin.castLE hK a)
  have hl (a : Fin N) : l a ∈ L := L.orderEmbOfFin_mem rfl (Fin.castLE hL a)
  have hm (a : Fin N) : m a ∈ M := M.orderEmbOfFin_mem rfl (Fin.castLE hM a)
  have hp (a : Fin r) (b : Fin N) : p a b ∈ P a :=
    (P a).orderEmbOfFin_mem rfl (Fin.castLE (hP a) b)
  obtain ⟨eK, eL, eM, eP, Q, R, S, hinh⟩ := hcommon N le_rfl X μ hμ
    (fun x a b c => B (fun i => p i (x i)) (k a) (l b) (m c))
    (fun x a b c => hB _ (fun i => hp i (x i)) _ (hk a) _ (hl b) _ (hm c))
  let k' := eK.trans k
  let l' := eL.trans l
  let m' := eM.trans m
  let p' (a : Fin r) := (eP a).trans (p a)
  let K' := univ.map k'
  let L' := univ.map l'
  let M' := univ.map m'
  let P' (a : Fin r) := univ.map (p' a)
  obtain ⟨x₀, _⟩ := exists_of_event_pos
    (show 0 < event μ (fun _ => True) by simp [event, mean_const hμ])
  let extendPair (a b : Fin t ↪ I) (F : Fin t → Fin t → X) (i j : I) : X :=
    Function.extend (a.prodMap b) (Function.uncurry F) (fun _ => x₀) (i, j)
  have hext (a b : Fin t ↪ I) (F : Fin t → Fin t → X) (i j : Fin t) :
      extendPair a b F (a i) (b j) = F i j :=
    (a.prodMap b).injective.extend_apply _ _ (i, j)
  refine ⟨K', L', M', P', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    extendPair k' l' Q, extendPair k' m' R, extendPair l' m' S, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact hk (eK a)
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact hl (eL a)
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact hm (eM a)
  · intro a x hx
    obtain ⟨b, _, rfl⟩ := mem_map.mp hx
    exact hp a (eP a b)
  · simp only [K', card_map, card_univ, Fintype.card_fin]
  · simp only [L', card_map, card_univ, Fintype.card_fin]
  · simp only [M', card_map, card_univ, Fintype.card_fin]
  · intro a
    simp only [P', card_map, card_univ, Fintype.card_fin]
  · intro x hx a ha b hb c hc
    have hpre (i : Fin r) : ∃ z : Fin t, p' i z = x i := by
      obtain ⟨z, _, hz⟩ := mem_map.mp (hx i)
      exact ⟨z, hz⟩
    choose y hy using hpre
    have hxy : x = fun i => p' i (y i) := funext (fun i => (hy i).symm)
    obtain ⟨a', _, rfl⟩ := mem_map.mp ha
    obtain ⟨b', _, rfl⟩ := mem_map.mp hb
    obtain ⟨c', _, rfl⟩ := mem_map.mp hc
    rw [hxy, hext, hext, hext]
    exact hinh y a' b' c'

end SingletonTransfer.Cherry.K5Averaging
