module

public import SingletonTransfer.Cherry.K5MixedLinkConfigurations
public import SingletonTransfer.Cherry.K5HoleClasses
public import SingletonTransfer.Cherry.K5TwoHoles

/-! The five-block contradiction behind the mixed middle-link lemma. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset WeightedKernel K5Averaging Palette

universe u v
attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] {X : Type v} [Fintype X]

/-- Four wide holes cannot exhibit the indicated three separations and
one intersection: the two intersection classes would give contradictory
two-valued labels. The accuracy and index bound are obtained from the
proved hole-classification theorem. -/
theorem exists_four_hole_pattern_obstruction {ε : ℝ} (hε : 0 < ε) :
    ∃ error : ℝ, 0 < error ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
        (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
        ∀ (J : Finset I) (Φ Ψ Ω Θ : PairSet I X), N ≤ J.card → A.Wicked μ ε →
          A.Hole μ J Φ error (1 / 3 + ε) → A.Hole μ J Ψ error (1 / 3 + ε) →
          A.Hole μ J Ω error (1 / 3 + ε) → A.Hole μ J Θ error (1 / 3 + ε) →
          DisjointAt μ J Φ Ω ε → DisjointAt μ J Ψ Θ ε →
          Intersects μ J Ω Θ ε → DisjointAt μ J Φ Ψ ε → False := by
  obtain ⟨error, he, hclasses⟩ := exists_two_hole_classes.{u,v} hε
  obtain ⟨n, hn⟩ := hclasses 4 2
  refine ⟨error, he, max 2 n, Nat.le_max_left _ _, ?_⟩
  intro I instOrder X instFinite A μ hμ J Φ Ψ Ω Θ hJ hw hΦ hΨ hΩ hΘ hΦΩ hΨΘ hΩΘ hΦΨ
  let F : Fin 4 → PairSet I X := ![Φ, Ψ, Ω, Θ]
  have hF (a : Fin 4) : A.Hole μ J (F a) error (1 / 3 + ε) := by
    fin_cases a <;> assumption
  obtain ⟨K, hKJ, hK, c, hc⟩ := hn I X A μ hμ J F (by omega) hw hF
  have h02 : c 0 ≠ c 2 := (hc 0 2).2.mpr (hΦΩ.restrict hKJ)
  have h13 : c 1 ≠ c 3 := (hc 1 3).2.mpr (hΨΘ.restrict hKJ)
  have h23 : c 2 = c 3 := (hc 2 3).1.mpr (hΩΘ.restrict hKJ)
  have h01 : c 0 = c 1 := by
    have h0 := (c 0).isLt
    have h1 := (c 1).isLt
    have h2 := (c 2).isLt
    have h3 := (c 3).isLt
    apply Fin.ext
    have hn02 : (c 0).val ≠ (c 2).val := fun h => h02 (Fin.ext h)
    have hn13 : (c 1).val ≠ (c 3).val := fun h => h13 (Fin.ext h)
    have he23 := congrArg Fin.val h23
    omega
  exact intersects_or_disjoint_exclusive hK ((hc 0 1).1.mp h01) (hΦΨ.restrict hKJ)

/-- The four inhabited triples associated with a dense mixed middle
neighbourhood force a five-clique. All preprocessing and the four-hole
obstruction are discharged internally. -/
theorem exists_order_middle_mixed_links {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ (J K L H M : Finset I) (R S T U V : I → I → X),
        N ≤ J.card → N ≤ K.card → N ≤ L.card → N ≤ H.card → N ≤ M.card →
        Disjoint J K → Disjoint J L → Disjoint J M →
        Disjoint K L → Disjoint K M → Disjoint L M →
        Disjoint H L → Disjoint H M →
        A.CompletionDense μ (1 / 3 + ε) →
        A.Inhabited J K L R S T → A.Inhabited J K M R S U →
        A.Inhabited H L M R S V → A.Inhabited K L M T U V →
        A.IntersectingLinks μ J K L R S ε →
        A.IntersectingLinks μ J K M R S ε →
        A.IntersectingLinks μ H L M R S ε →
        A.IntersectingLinks μ M J H (fun i j => S j i) (fun i j => S j i) ε →
        Nonempty A.FiveWitness := by
  obtain ⟨error, he, n₀, hn₀, hpattern⟩ := exists_four_hole_pattern_obstruction.{u,v} hε
  by_cases hd : 1 / 3 + ε ≤ 1
  · have hdpos : 0 < 1 / 3 + ε := by linarith
    obtain ⟨n₄, h₄⟩ := exists_preprocessed_links.{u,v} n₀ hε hdpos hd he
    let s₃ := max n₀ n₄
    obtain ⟨n₃, h₃⟩ := exists_preprocessed_links.{u,v} s₃ hε hdpos hd he
    let s₂ := max s₃ n₃
    obtain ⟨n₂, h₂⟩ := exists_preprocessed_links.{u,v} s₂ hε hdpos hd he
    let s₁ := max s₂ n₂
    obtain ⟨n₁, h₁⟩ := exists_preprocessed_links.{u,v} s₁ hε hdpos hd he
    let N := max n₁ (max n₂ (max n₃ n₄)) + 3
    refine ⟨N, by omega, ?_⟩
    intro I instOrder X instFinite A μ hμ J K L H M R S T U V
      hJ hK hL hH hM hJK hJL hJM hKL hKM hLM hHL hHM hdense
      hRST hRSU hRSV hTUV hRS₁ hRS₂ hRS₃ hSS
    by_contra hfree
    obtain ⟨J₁, K₁, L₁, hJ₁, hK₁, hL₁, hcJ₁, hcK₁, hcL₁, _, hclass₁⟩ :=
      h₁ I X A μ hμ J K L R S T (by omega) (by omega) (by omega)
        hJK hJL hKL hRST hdense hfree
    obtain ⟨J₂, K₂, M₂, hJ₂, hK₂, hM₂, hcJ₂, hcK₂, hcM₂, hholes₂, hclass₂⟩ :=
      h₂ I X A μ hμ J₁ K₁ M R S U
        (by rw [hcJ₁]; exact Nat.le_max_right _ _)
        (by rw [hcK₁]; exact Nat.le_max_right _ _) (by omega)
        (hJK.mono hJ₁ hK₁) (hJM.mono_left hJ₁) (hKM.mono_left hK₁)
        (hRSU.restrict hJ₁ hK₁ (Subset.refl _)) hdense hfree
    have hJ₂J := hJ₂.trans hJ₁
    have hK₂K := hK₂.trans hK₁
    obtain ⟨H₃, L₃, M₃, hH₃, hL₃, hM₃, hcH₃, hcL₃, hcM₃, hholes₃, hclass₃⟩ :=
      h₃ I X A μ hμ H L₁ M₂ R S V (by omega)
        (by rw [hcL₁]; dsimp [s₁, s₂]; omega)
        (by rw [hcM₂]; exact Nat.le_max_right _ _)
        (hHL.mono_right hL₁) (hHM.mono_right hM₂) (hLM.mono hL₁ hM₂)
        (hRSV.restrict (Subset.refl _) hL₁ hM₂) hdense hfree
    have hL₃L := hL₃.trans hL₁
    have hM₃M := hM₃.trans hM₂
    obtain ⟨K₄, L₄, M₄, hK₄, hL₄, hM₄, hcK₄, hcL₄, hcM₄, _, hclass₄⟩ :=
      h₄ I X A μ hμ K₂ L₃ M₃ T U V
        (by rw [hcK₂]; dsimp [s₂, s₃]; omega)
        (by rw [hcL₃]; exact Nat.le_max_right _ _)
        (by rw [hcM₃]; exact Nat.le_max_right _ _)
        (hKL.mono hK₂K hL₃L) (hKM.mono hK₂K hM₃M) (hLM.mono hL₃L hM₃M)
        (hTUV.restrict hK₂K hL₃L hM₃M) hdense hfree
    have hK₄K := hK₄.trans hK₂K
    have hL₄L := hL₄.trans hL₃L
    have hM₄M := hM₄.trans hM₃M
    have hJn : J₂.Nonempty := card_pos.mp (by rw [hcJ₂]; dsimp [s₂, s₃]; omega)
    have hHn : H₃.Nonempty := card_pos.mp (by rw [hcH₃]; dsimp [s₃]; omega)
    have hKn : K₄.Nonempty := card_pos.mp (by omega)
    have hLn : L₄.Nonempty := card_pos.mp (by omega)
    have hMn : M₄.Nonempty := card_pos.mp (by omega)
    have hJtwo : 2 ≤ J₂.card := by rw [hcJ₂]; dsimp [s₂, s₃]; omega
    have hHtwo : 2 ≤ H₃.card := by rw [hcH₃]; dsimp [s₃]; omega
    have hc₁ := hclass₁.restrict hJ₂ (hK₄.trans hK₂) (hL₄.trans hL₃)
    have hc₂ := hclass₂.restrict (Subset.refl J₂) hK₄ (hM₄.trans hM₃)
    have hc₃ := hclass₃.restrict (Subset.refl H₃) hL₄ hM₄
    have hd₁ := hc₁.disjoint_of_first_intersect hJtwo hKn hLn
      (hRS₁.restrict hJ₂J hK₄K hL₄L)
    have hd₂ := hc₂.disjoint_of_first_intersect hJtwo hKn hMn
      (hRS₂.restrict hJ₂J hK₄K hM₄M)
    have hd₃ := hc₃.disjoint_of_first_intersect hHtwo hLn hMn
      (hRS₃.restrict hH₃ hL₄L hM₄M)
    have hTU : A.IntersectingLinks μ K₄ L₄ M₄ T U ε :=
      intersecting_links_of_common_disjoint hμ hdense
        (hJK.mono hJ₂J hK₄K).symm (hKL.mono hK₄K hL₄L)
        (hKM.mono hK₄K hM₄M) hJn hd₁.1 hd₂.1
    have hdUV := (hclass₄.disjoint_of_first_intersect (by omega) hLn hMn hTU).2
    obtain ⟨j, hj⟩ := hJn
    obtain ⟨k, hk⟩ := hKn
    obtain ⟨l, hl⟩ := hLn
    obtain ⟨y, hy⟩ := hHn
    exact hpattern I X A μ hμ M₄
      (A.link (fun a b => U b a) k) (A.link (fun a b => V b a) l)
      (A.link (fun a b => S b a) j) (A.link (fun a b => S b a) y)
      (by omega) ⟨hdense, hfree⟩
      ((hholes₂.2.2.2.2.2 k (hK₄ hk)).restrict (hM₄.trans hM₃))
      ((hholes₃.2.2.2.2.2 l (hL₄ hl)).restrict hM₄)
      ((hholes₂.2.2.2.1 j hj).restrict (hM₄.trans hM₃))
      ((hholes₃.2.2.2.1 y hy).restrict hM₄)
      (hd₂.2 j hj k hk).symm (hd₃.2 y hy l hl).symm
      ((hSS j (hJ₂J hj) y (hH₃ hy)).restrict hM₄M) (hdUV k hk l hl)
  · refine ⟨3, le_rfl, ?_⟩
    intro I instOrder X instFinite A μ hμ J K L H M R S T U V
      hJ _ _ _ _ _ _ _ _ _ _ _ _ hdense _ _ _ _ _ _ _ _
    exact (hd (hdense.le_one_of_three hμ J hJ)).elim

end SingletonTransfer.Cherry.PairSystem
