module

public import SingletonTransfer.Constructions.F32DoubleStarImproved
public import SingletonTransfer.Constructions.F32CliqueDouble
public import SingletonTransfer.Hypergraph.F32WeightedExtension

/-! Sum the finite double-star and double-clique link inequalities over the
actual host vertices. The resulting bounds hold at every finite host order. -/

@[expose] public section

namespace SingletonTransfer.F32

open ThreeGraph
open scoped BigOperators

universe u v
variable {V : Type u} {I : Type v} [DecidableEq V] [Fintype V]

theorem sum_link_count (G : ThreeGraph V) (s : Finset I) (p : I → V × V) :
    (∑ z, ((s.filter fun i => G.Edge z (p i).1 (p i).2).card : ℝ)) =
      ∑ i ∈ s, (G.codegree (p i).1 (p i).2 : ℝ) := by
  classical
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun z => G.Edge z (p i).1 (p i).2) =
      (fun z => G.Edge (p i).1 (p i).2 z) := by
    funext z
    exact propext (G.edge_rotate _ _ _)
  have he' (z : V) : G.Edge z (p i).1 (p i).2 = G.Edge (p i).1 (p i).2 z := congrFun he z
  simp_rw [he']
  rw [← Finset.sum_filter]
  simp [ThreeGraph.codegree, ThreeGraph.neighbors]

theorem sum_link_count_lower (G : ThreeGraph V) (s : Finset I) (p : I → V × V)
    (hp : ∀ i ∈ s, (p i).1 ≠ (p i).2) {δ : ℝ} (hδ : G.HasMinCodegree δ) :
    s.card * δ ≤ ∑ z, ((s.filter fun i => G.Edge z (p i).1 (p i).2).card : ℝ) := by
  rw [sum_link_count]
  calc
    (s.card:ℝ)*δ = ∑ _i ∈ s, δ := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => hδ _ _ (hp i hi)

namespace StarWitness

variable {G : ThreeGraph V} {k : ℕ}

theorem weighted_codegree_bound (S : StarWitness G 2 k) {A B C δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : G.HasMinCodegree δ)
    (hload : ∀ z, A * S.centerPairIndicator z +
      B * ((S.centerLink z 0).card + (S.centerLink z 1).card) +
      2 * (S.leafLink z).card ≤ C) :
    δ * (A + 2*k*B + 2*k*(k-1:ℕ)) ≤ C * Fintype.card V := by
  classical
  have hc : δ ≤ ∑ z, (S.centerPairIndicator z : ℝ) := by
    have hh := hδ (S.center 0) (S.center 1)
      (fun h => (by decide : (0:Fin 2) ≠ 1) (S.center_injective h))
    have he : (fun z => G.Edge z (S.center 0) (S.center 1)) =
        (fun z => G.Edge (S.center 0) (S.center 1) z) := by
      funext z; exact propext (G.edge_rotate _ _ _)
    simpa only [centerPairIndicator, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ThreeGraph.codegree, ThreeGraph.neighbors] using hh
  have ha (x : Fin 2) : (k:ℝ)*δ ≤ ∑ z, ((S.centerLink z x).card : ℝ) := by
    simpa only [Finset.card_univ, Fintype.card_fin, centerLink] using
      sum_link_count_lower G (Finset.univ : Finset (Fin k))
        (fun i => (S.center x,S.leaf i)) (fun i _ => S.center_ne_leaf x i) hδ
  have hl : (k:ℝ)*(k-1:ℕ)*δ ≤ ∑ z, ((S.leafLink z).card : ℝ) := by
    have hp : ∀ p ∈ (Finset.univ : Finset (Fin k)).offDiag,
        S.leaf p.1 ≠ S.leaf p.2 := by
      intro p hp h
      exact (Finset.mem_offDiag.mp hp).2.2 (S.leaf_injective h)
    have hh := sum_link_count_lower G (Finset.univ : Finset (Fin k)).offDiag
      (fun p => (S.leaf p.1,S.leaf p.2)) hp hδ
    have hcard : (Finset.univ : Finset (Fin k)).offDiag.card = k*(k-1) := by
      simp [Finset.offDiag_card, Nat.mul_sub_left_distrib]
    simpa only [hcard,Nat.cast_mul,leafLink] using hh
  have hsum := Finset.sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset V)) => hload z)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hca := mul_le_mul_of_nonneg_left hc hA
  have hba := mul_le_mul_of_nonneg_left (ha 0) hB
  have hbb := mul_le_mul_of_nonneg_left (ha 1) hB
  nlinarith

theorem doubleStar_codegree_bound (S : StarWitness G 2 k) (hk : 3 ≤ k)
    (hfree : G.Free Direct.f32) {δ : ℝ} (hδ : G.HasMinCodegree δ) :
    (3*(k:ℝ)-1)*δ ≤ k * Fintype.card V := by
  have hk1 : 1 ≤ k := by omega
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hh := S.weighted_codegree_bound (A := 2*((k:ℝ)-1)^2) (B := k-1)
    (C := 2*k*(k-1)) (by positivity) (by linarith) hδ (by
      intro z
      have h := S.doubleStar_load_le hk hfree z
      have h' : (2:ℝ) * ((k-1:ℕ):ℝ)^2 * S.centerPairIndicator z +
          ((k-1:ℕ):ℝ) * ((S.centerLink z 0).card + (S.centerLink z 1).card) +
          2 * (S.leafLink z).card ≤ 2*k*((k-1:ℕ):ℝ) := by exact_mod_cast h
      simpa only [Nat.cast_sub hk1,Nat.cast_one] using h')
  rw [Nat.cast_sub hk1,Nat.cast_one] at hh
  have hf : 0 < 2*((k:ℝ)-1) := by linarith
  apply (mul_le_mul_iff_right₀ hf).mp
  nlinarith [hh]

theorem doubleStar_improved_codegree_bound (S : StarWitness G 2 k) (hk : 3 ≤ k)
    (hfree : G.Free Direct.f32) (hfour : G.Free cliqueFour)
    (hstar : G.Free (star 1 (k+1))) {δ : ℝ} (hδ : G.HasMinCodegree δ) :
    3*δ ≤ Fintype.card V := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hk' : (2:ℝ) < k := by exact_mod_cast (show 2 < k by omega)
  have hh := S.weighted_codegree_bound (A := 2*k*((k:ℝ)-2)) (B := k)
    (C := 2*k*(k-1)) (by positivity) (by positivity) hδ (by
      intro z
      have h := S.doubleStar_improved_load_le hk hfree
        (fun _ _ _ _ => free_cliqueFour_edge_exclusion hfour) hstar z
      have h' : (2:ℝ) * k * ((k-2:ℕ):ℝ) * S.centerPairIndicator z +
          (k:ℝ) * ((S.centerLink z 0).card + (S.centerLink z 1).card) +
          2 * (S.leafLink z).card ≤ 2*k*((k-1:ℕ):ℝ) := by exact_mod_cast h
      simpa only [Nat.cast_sub hk1,Nat.cast_sub hk2,Nat.cast_one,Nat.cast_ofNat] using h')
  rw [Nat.cast_sub hk1,Nat.cast_one] at hh
  have hf : 0 < 2*(k:ℝ)*((k:ℝ)-1) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  apply (mul_le_mul_iff_right₀ hf).mp
  nlinarith [hh]

end StarWitness

theorem doubleClique_codegree_bound {G : ThreeGraph V} (hfree : G.Free Direct.f32)
    (f : ThreeGraph.Embedding doubleCliqueFour G) {δ : ℝ} (hδ : G.HasMinCodegree δ) :
    3*δ ≤ Fintype.card V := by
  let p : Fin 6 → V × V := fun i => (f (cliquePairs i).1,f (cliquePairs i).2)
  have hp : ∀ i, (p i).1 ≠ (p i).2 := by
    intro i h
    have hh := f.injective h
    have hn : ∀ i : Fin 6, (cliquePairs i).1 ≠ (cliquePairs i).2 := by decide
    exact hn i hh
  have hh := weighted_extension_bound G p (fun _ => 1) hp (by intro i; norm_num)
    ∅ (C := 2) (by norm_num) hδ (by
      intro z _
      have h := doubleClique_link_card_le_two hfree f z
      have h' : ((Finset.univ.filter (fun i : Fin 6 =>
        G.Edge (f (cliquePairs i).1) (f (cliquePairs i).2) z)).card : ℝ) ≤ 2 := by
        exact_mod_cast h
      simpa only [linkLoad,p,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,
        Nat.cast_one,Nat.cast_zero] using h')
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Finset.card_empty,Nat.cast_zero,zero_mul,add_zero,Nat.cast_ofNat] at hh
  linarith

end SingletonTransfer.F32
