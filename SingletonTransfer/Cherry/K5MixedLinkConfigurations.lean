module

public import SingletonTransfer.Cherry.K5LinkPreprocessing

/-!
# Mixed-link configurations for the two-transversal hole lemmas

The contradiction uses actual completion masses and the homogeneous link
classification. No union lemma or missing two-transversal assertion is
assumed here.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset WeightedKernel K5Averaging Palette

universe u v
attribute [local instance] Classical.propDecidable

variable {I : Type u} {X : Type v} [Fintype X]

theorem intersecting_disjoint_links_exclusive {A : PairSystem I X} {μ : X → ℝ}
    {K L M : Finset I} {Q R : I → I → X} {δ : ℝ}
    (hK : 2 ≤ K.card) (hL : L.Nonempty) (hM : M.Nonempty)
    (hi : A.IntersectingLinks μ K L M Q R δ)
    (hd : A.DisjointLinks μ K L M Q R δ) : False := by
  obtain ⟨l, hl⟩ := hL
  obtain ⟨m, hm⟩ := hM
  exact intersects_or_disjoint_exclusive hK (hi l hl m hm) (hd l hl m hm)

theorem LinkClassification.disjoint_of_first_intersect
    {A : PairSystem I X} {μ : X → ℝ} {K L M : Finset I}
    {Q R S : I → I → X} {δ : ℝ}
    (h : A.LinkClassification μ K L M Q R S δ)
    (hK : 2 ≤ K.card) (hL : L.Nonempty) (hM : M.Nonempty)
    (hi : A.IntersectingLinks μ K L M Q R δ) :
    A.DisjointLinks μ L K M (fun i j => Q j i) S δ ∧
      A.DisjointLinks μ M K L (fun i j => R j i) (fun i j => S j i) δ := by
  rcases h.2.2.2 with hd | hd | hd
  · exact (intersecting_disjoint_links_exclusive hK hL hM hi hd.1).elim
  · exact (intersecting_disjoint_links_exclusive hK hL hM hi hd.1).elim
  · exact hd

theorem LinkClassification.not_first_and_third
    {A : PairSystem I X} {μ : X → ℝ} {K L M : Finset I}
    {Q R S : I → I → X} {δ : ℝ}
    (h : A.LinkClassification μ K L M Q R S δ)
    (hK : 2 ≤ K.card) (hL : L.Nonempty) (hM : 2 ≤ M.card)
    (hi : A.IntersectingLinks μ K L M Q R δ)
    (hi' : A.IntersectingLinks μ M K L (fun i j => R j i) (fun i j => S j i) δ) :
    False := by
  have hKn : K.Nonempty := card_pos.mp (by omega)
  have hMn : M.Nonempty := card_pos.mp (by omega)
  rcases h.2.2.2 with hd | hd | hd
  · exact intersecting_disjoint_links_exclusive hK hL hMn hi hd.1
  · exact intersecting_disjoint_links_exclusive hK hL hMn hi hd.1
  · exact intersecting_disjoint_links_exclusive hM hKn hL hi' hd.2

/-- If two link families avoid the same wide reference link, the two
families intersect. This is the three-set mass calculation used twice
in Lemma 4.15. -/
theorem intersecting_links_of_common_disjoint
    {A : PairSystem I X} {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    {K J L M : Finset I} {P Q R : I → I → X} {ε : ℝ}
    (hdense : A.CompletionDense μ (1 / 3 + ε))
    (hKJ : Disjoint K J) (hKL : Disjoint K L) (hKM : Disjoint K M)
    (hJ : J.Nonempty)
    (hPQ : A.DisjointLinks μ K J L P Q ε)
    (hPR : A.DisjointLinks μ K J M P R ε) :
    A.IntersectingLinks μ K L M Q R ε := by
  obtain ⟨x, hx⟩ := hJ
  have hxK : x ∉ K := fun h => disjoint_left.mp hKJ h hx
  have hPwidth := hdense.link_width P K x hxK
  intro l hl m hm i hi j hj hij
  have hlK : l ∉ K := fun h => disjoint_left.mp hKL h hl
  have hmK : m ∉ K := fun h => disjoint_left.mp hKM h hm
  have hQwidth := hdense.link_width Q K l hlK
  have hRwidth := hdense.link_width R K m hmK
  exact (two_avoiding_wide_set_intersect hμ (A.link Q l i j)
    (A.link R m i j) (A.link P x i j)
    (hQwidth i hi j hj hij) (hRwidth i hi j hj hij) (hPwidth i hi j hj hij)
    ((hPQ x hx l hl).symm i hi j hj hij)
    ((hPR x hx m hm).symm i hi j hj hij)).le

/-- The four inhabited triples arising in Lemma 4.15 cannot all have
classified links: three forced intersections create two intersections
in the fourth triple. -/
theorem four_mixed_link_configuration_impossible
    {A : PairSystem I X} {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    {J K L M : Finset I} {Q R T U V : I → I → X} {ε : ℝ}
    (hdense : A.CompletionDense μ (1 / 3 + ε))
    (hJK : Disjoint J K) (_hJL : Disjoint J L) (hJM : Disjoint J M)
    (hKL : Disjoint K L) (hKM : Disjoint K M) (hLM : Disjoint L M)
    (hJ : 2 ≤ J.card) (hK : 2 ≤ K.card) (hL : 2 ≤ L.card) (hM : 2 ≤ M.card)
    (hQRT : A.LinkClassification μ J K L Q R T ε)
    (hQRU : A.LinkClassification μ J K M Q R U ε)
    (hQRV : A.LinkClassification μ J L M Q R V ε)
    (hTUV : A.LinkClassification μ K L M T U V ε)
    (hQR₁ : A.IntersectingLinks μ J K L Q R ε)
    (hQR₂ : A.IntersectingLinks μ J K M Q R ε)
    (hQR₃ : A.IntersectingLinks μ J L M Q R ε) : False := by
  have hJn : J.Nonempty := card_pos.mp (by omega)
  have hKn : K.Nonempty := card_pos.mp (by omega)
  have hLn : L.Nonempty := card_pos.mp (by omega)
  have hMn : M.Nonempty := card_pos.mp (by omega)
  have hQT_RT := hQRT.disjoint_of_first_intersect hJ hKn hLn hQR₁
  have hQU_RU := hQRU.disjoint_of_first_intersect hJ hKn hMn hQR₂
  have hQV_RV := hQRV.disjoint_of_first_intersect hJ hLn hMn hQR₃
  have hTU : A.IntersectingLinks μ K L M T U ε :=
    intersecting_links_of_common_disjoint hμ hdense hJK.symm hKL hKM hJn
      hQT_RT.1 hQU_RU.1
  have hUV : A.IntersectingLinks μ M K L (fun i j => U j i) (fun i j => V j i) ε :=
    intersecting_links_of_common_disjoint hμ hdense hJM.symm hKM.symm hLM.symm hJn
      hQU_RU.2 hQV_RV.2
  exact hTUV.not_first_and_third hK hLn hM hTU hUV

/-- Four actual inhabited triples with the prescribed three mixed-link
intersections force a five-clique on sufficiently large disjoint blocks. -/
theorem exists_order_four_mixed_links {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ (J K L M : Finset I) (Q R T U V : I → I → X),
      N ≤ J.card → N ≤ K.card → N ≤ L.card → N ≤ M.card →
      Disjoint J K → Disjoint J L → Disjoint J M →
      Disjoint K L → Disjoint K M → Disjoint L M →
      A.CompletionDense μ (1 / 3 + ε) →
      A.Inhabited J K L Q R T → A.Inhabited J K M Q R U →
      A.Inhabited J L M Q R V → A.Inhabited K L M T U V →
      A.IntersectingLinks μ J K L Q R ε →
      A.IntersectingLinks μ J K M Q R ε →
      A.IntersectingLinks μ J L M Q R ε → Nonempty A.FiveWitness := by
  obtain ⟨n₄, h₄⟩ := exists_classified_links.{u,v} 2 hε
  let s₃ := max 2 n₄
  obtain ⟨n₃, h₃⟩ := exists_classified_links.{u,v} s₃ hε
  let s₂ := max s₃ n₃
  obtain ⟨n₂, h₂⟩ := exists_classified_links.{u,v} s₂ hε
  let s₁ := max s₂ n₂
  obtain ⟨n₁, h₁⟩ := exists_classified_links.{u,v} s₁ hε
  let N := max n₁ (max n₂ (max n₃ n₄)) + 2
  refine ⟨N, by omega, ?_⟩
  intro I instOrder X instFinite A μ hμ J K L M Q R T U V
    hJ hK hL hM hJK hJL hJM hKL hKM hLM hdense hQRT hQRU hQRV hTUV
    hQR₁ hQR₂ hQR₃
  by_contra hfree
  obtain ⟨J₁, K₁, L₁, hJ₁, hK₁, hL₁, hcJ₁, hcK₁, hcL₁, hclass₁⟩ :=
    h₁ I X A μ hμ J K L Q R T (by omega) (by omega) (by omega)
      hJK hJL hKL hQRT hfree
  obtain ⟨J₂, K₂, M₂, hJ₂, hK₂, hM₂, hcJ₂, hcK₂, hcM₂, hclass₂⟩ :=
    h₂ I X A μ hμ J₁ K₁ M Q R U
      (by rw [hcJ₁]; exact Nat.le_max_right _ _)
      (by rw [hcK₁]; exact Nat.le_max_right _ _) (by omega)
      (hJK.mono hJ₁ hK₁) (hJM.mono_left hJ₁) (hKM.mono_left hK₁)
      (hQRU.restrict hJ₁ hK₁ (Subset.refl _)) hfree
  have hJ₂J := hJ₂.trans hJ₁
  have hK₂K := hK₂.trans hK₁
  obtain ⟨J₃, L₃, M₃, hJ₃, hL₃, hM₃, hcJ₃, hcL₃, hcM₃, hclass₃⟩ :=
    h₃ I X A μ hμ J₂ L₁ M₂ Q R V
      (by rw [hcJ₂]; exact Nat.le_max_right _ _)
      (by rw [hcL₁]; dsimp [s₁, s₂]; omega)
      (by rw [hcM₂]; exact Nat.le_max_right _ _)
      (hJL.mono hJ₂J hL₁) (hJM.mono hJ₂J hM₂) (hLM.mono hL₁ hM₂)
      (hQRV.restrict hJ₂J hL₁ hM₂) hfree
  have hJ₃J := hJ₃.trans hJ₂J
  have hL₃L := hL₃.trans hL₁
  have hM₃M := hM₃.trans hM₂
  obtain ⟨K₄, L₄, M₄, hK₄, hL₄, hM₄, hcK₄, hcL₄, hcM₄, hclass₄⟩ :=
    h₄ I X A μ hμ K₂ L₃ M₃ T U V
      (by rw [hcK₂]; dsimp [s₂, s₃]; omega)
      (by rw [hcL₃]; exact Nat.le_max_right _ _)
      (by rw [hcM₃]; exact Nat.le_max_right _ _)
      (hKL.mono hK₂K hL₃L) (hKM.mono hK₂K hM₃M) (hLM.mono hL₃L hM₃M)
      (hTUV.restrict hK₂K hL₃L hM₃M) hfree
  obtain ⟨J₄, hJ₄, hcJ₄⟩ := exists_subset_card_eq
    (show 2 ≤ J₃.card by rw [hcJ₃]; exact Nat.le_max_left _ _)
  have hJ₄J := hJ₄.trans hJ₃J
  have hK₄K := hK₄.trans hK₂K
  have hL₄L := hL₄.trans hL₃L
  have hM₄M := hM₄.trans hM₃M
  exact four_mixed_link_configuration_impossible hμ hdense
    (hJK.mono hJ₄J hK₄K) (hJL.mono hJ₄J hL₄L) (hJM.mono hJ₄J hM₄M)
    (hKL.mono hK₄K hL₄L) (hKM.mono hK₄K hM₄M) (hLM.mono hL₄L hM₄M)
    (by omega) (by omega) (by omega) (by omega)
    (hclass₁.restrict (hJ₄.trans (hJ₃.trans hJ₂)) (hK₄.trans hK₂) (hL₄.trans hL₃))
    (hclass₂.restrict (hJ₄.trans hJ₃) hK₄ (hM₄.trans hM₃))
    (hclass₃.restrict hJ₄ hL₄ hM₄) hclass₄
    (hQR₁.restrict hJ₄J hK₄K hL₄L) (hQR₂.restrict hJ₄J hK₄K hM₄M)
    (hQR₃.restrict hJ₄J hL₄L hM₄M)

end SingletonTransfer.Cherry.PairSystem
