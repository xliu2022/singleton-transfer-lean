module

public import SingletonTransfer.Hypergraph.OneFreeCoordinate
public import SingletonTransfer.Density.Test

/-!
# Restriction with one free coordinate

The only possible extra completions after extending tests from a vertex set
are the vertices outside that set.  The estimate below counts them exactly.
-/

@[expose] public section

namespace SingletonTransfer

open TestSystem

universe u

variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

namespace TestSystem

/-- Extending tests from `Z` creates at most `|V∖Z|` extra completions per
assignment to the tested coordinates. -/
theorem edgeCount_push_subtype_le (G : KGraph k V) {S : TestSystem k}
    (Z : Finset V) (Q : Relations S Z) (f : Fin k)
    (hf : Avoids S f) (hc : CoversOthers S f) :
    edgeCount G S (Q.push (Function.Embedding.subtype (· ∈ Z))) ≤
      edgeCount (G.induce Z) S Q +
        (Fintype.card V - Z.card) * (prefixDomain S Q f hf).card := by
  let e : Z ↪ V := Function.Embedding.subtype (· ∈ Z)
  let A := (domain S (Q.push e)).filter fun x => x ∈ G.toPalette.tuples
  have he : Finset.univ.image e = Z := by
    ext v
    simp [e]
  have hins : A.filter (fun x => x f ∈ Z) =
      ((domain S Q).filter (fun x => x ∈ (G.induce Z).toPalette.tuples)).image
        (fun x => e ∘ x) := by
    calc
      A.filter (fun x => x f ∈ Z) =
          ((domain S (Q.push e)).filter (fun x => x f ∈ Z)).filter
            (fun x => x ∈ G.toPalette.tuples) := by
              ext x
              simp only [A, Finset.mem_filter]
              tauto
      _ = ((domain S Q).image (fun x => e ∘ x)).filter
            (fun x => x ∈ G.toPalette.tuples) := by
              have hfilter : (domain S (Q.push e)).filter (fun x => x f ∈ Z) =
                  (domain S Q).image (fun x => e ∘ x) := by
                simpa only [he] using filter_domain_push Q e f hf hc
              rw [hfilter]
      _ = _ := by
        rw [Finset.filter_image]
        congr 1
        ext x
        simp only [Finset.mem_filter, KGraph.mem_toPalette, KGraph.tupleEdge_comp,
          KGraph.mem_edges_induce]
        rfl
  have hcardins : (A.filter (fun x => x f ∈ Z)).card = edgeCount (G.induce Z) S Q := by
    rw [hins, Finset.card_image_of_injective]
    · rfl
    · intro x y h
      funext i
      exact e.injective (congrFun h i)
  have hout : A.filter (fun x => x f ∉ Z) ⊆
      (domain S (Q.push e)).filter (fun x => x f ∈ Finset.univ \ Z) := by
    intro x hx
    obtain ⟨hxA, hxf⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxA).1, by simp [hxf]⟩
  have hcardout : (A.filter (fun x => x f ∉ Z)).card ≤
      (Fintype.card V - Z.card) * (prefixDomain S Q f hf).card := by
    calc
      _ ≤ ((domain S (Q.push e)).filter (fun x => x f ∈ Finset.univ \ Z)).card :=
        Finset.card_le_card hout
      _ = _ := by
        rw [card_filter_domain_free _ f hf, card_prefixDomain_push Q e f hf hc,
          Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ]
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun x => x f ∈ Z)
  change A.card ≤ _
  omega

end TestSystem

namespace KGraph

/-- A form without quotients, useful for uniform quantitative applications. -/
theorem TestDense.induce_oneFreeCoordinate_of_bounds {G : KGraph k V}
    {S : TestSystem k} {d η b ε : ℝ} (hG : G.TestDense S d η)
    (Z : Finset V) (f : Fin k) (hf : Avoids S f) (hc : CoversOthers S f)
    (hb : b * Z.card ≤ d * Fintype.card V - (Fintype.card V - Z.card : ℕ))
    (hε : η * (Fintype.card V : ℝ) ^ k ≤ ε * (Z.card : ℝ) ^ k) :
    (G.induce Z).TestDense S b ε := by
  intro Q
  let e : Z ↪ V := Function.Embedding.subtype (· ∈ Z)
  have hmain := hG (Q.push e)
  have he := edgeCount_push_subtype_le G Z Q f hf hc
  have he' : (edgeCount G S (Q.push e) : ℝ) ≤
      edgeCount (G.induce Z) S Q +
        (Fintype.card V - Z.card : ℕ) * (prefixDomain S Q f hf).card := by
    exact_mod_cast he
  rw [card_domain_eq _ f hf, card_prefixDomain_push Q e f hf hc] at hmain
  rw [card_domain_eq Q f hf]
  simp only [Fintype.card_coe, Nat.cast_mul] at hmain ⊢
  have hb' := mul_le_mul_of_nonneg_right hb
    (Nat.cast_nonneg (prefixDomain S Q f hf).card : (0 : ℝ) ≤ _)
  nlinarith

/-- Restriction to a proportion `w` transforms the density to
`1 - (1-d)/w` and the additive error to `η/w^k`. -/
theorem TestDense.induce_oneFreeCoordinate {G : KGraph k V}
    {S : TestSystem k} {d η : ℝ} (hG : G.TestDense S d η)
    (Z : Finset V) (hZ : 0 < Z.card) (f : Fin k)
    (hf : Avoids S f) (hc : CoversOthers S f) :
    (G.induce Z).TestDense S
      (1 - (1 - d) / ((Z.card : ℝ) / Fintype.card V))
      (η / (((Z.card : ℝ) / Fintype.card V) ^ k)) := by
  have hZn : Z.card ≤ Fintype.card V := Finset.card_le_univ Z
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (hZ.trans_le hZn)
  have hz : (0 : ℝ) < Z.card := Nat.cast_pos.mpr hZ
  apply hG.induce_oneFreeCoordinate_of_bounds Z f hf hc
  · rw [Nat.cast_sub hZn]
    have heq : (1 - (1 - d) / ((Z.card : ℝ) / Fintype.card V)) * Z.card =
        d * Fintype.card V - ((Fintype.card V : ℝ) - Z.card) := by
      field_simp
      ring
    exact heq.le
  · have heq : η / (((Z.card : ℝ) / Fintype.card V) ^ k) * (Z.card : ℝ) ^ k =
        η * (Fintype.card V : ℝ) ^ k := by
      rw [div_pow, div_div_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero _ hz.ne')]
    exact heq.ge

/-- The union-size formulation needs no preselected free coordinate. -/
theorem TestDense.induce_of_card_test_union {G : KGraph k V}
    {S : TestSystem k} {d η : ℝ} (hG : G.TestDense S d η)
    (hk : 0 < k) (hS : (S.biUnion id).card = k - 1)
    (Z : Finset V) (hZ : 0 < Z.card) :
    (G.induce Z).TestDense S
      (1 - (1 - d) / ((Z.card : ℝ) / Fintype.card V))
      (η / (((Z.card : ℝ) / Fintype.card V) ^ k)) := by
  obtain ⟨f, hf, hc⟩ := exists_freeCoordinate_of_card_union S hk hS
  exact hG.induce_oneFreeCoordinate Z hZ f hf hc

end KGraph

end SingletonTransfer
