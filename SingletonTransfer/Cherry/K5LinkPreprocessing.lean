module

public import SingletonTransfer.Cherry.K5LinkHoles
public import SingletonTransfer.Cherry.K5HoleTransitivity

/-!
# Simultaneous preprocessing of inhabited transversals

Weighted finite versions of Corollaries 4.4, 4.7 and 4.8 of
Berger--Piga--Reiher--Rödl--Schacht, arXiv:2206.07354.  All index bounds
precede the finite alphabet, probability law, pair system and prescribed
transversals.  The hole and intersection conclusions use their actual
finite probability masses.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

universe u v w z
attribute [local instance] Classical.propDecidable

namespace Ramsey

theorem exists_mono_three_product_faces (r s q m n p : ℕ) (κ : Type w)
    [Fintype κ] [Nonempty κ] :
    ∃ N M P : ℕ, ∀ C : Face r (Fin N) → Face s (Fin M) → Face q (Fin P) → κ,
      ∃ f : Fin m ↪o Fin N, ∃ g : Fin n ↪o Fin M, ∃ h : Fin p ↪o Fin P,
        ∃ c : κ, ∀ e e' e'',
          C (Face.map f.toEmbedding e) (Face.map g.toEmbedding e')
            (Face.map h.toEmbedding e'') = c := by
  obtain ⟨N, hN⟩ := exists_mono_faces r m κ
  obtain ⟨M, P, hMP⟩ := exists_mono_product_faces s q n p (Face r (Fin N) → κ)
  refine ⟨N, M, P, ?_⟩
  intro C
  obtain ⟨g, h, col, hcol⟩ := hMP (fun e' e'' e => C e e' e'')
  obtain ⟨f, c, hc⟩ := hN col
  refine ⟨f, g, h, c, ?_⟩
  intro e e' e''
  exact (congrFun (hcol e' e'') (Face.map f.toEmbedding e)).trans (hc e)

theorem exists_mono_three_product_subsets (r s q m n p : ℕ) (κ : Type z)
    [Fintype κ] [Nonempty κ] :
    ∃ N M P : ℕ, ∀ (I : Type u) [LinearOrder I] (J : Type v) [LinearOrder J]
      (H : Type w) [LinearOrder H] (K : Finset I) (L : Finset J) (U : Finset H),
      N ≤ K.card → M ≤ L.card → P ≤ U.card →
      ∀ C : Face r I → Face s J → Face q H → κ,
      ∃ K' : Finset I, ∃ L' : Finset J, ∃ U' : Finset H,
        K' ⊆ K ∧ L' ⊆ L ∧ U' ⊆ U ∧
        K'.card = m ∧ L'.card = n ∧ U'.card = p ∧
        ∃ c : κ, ∀ e e' e'',
          e.val ⊆ K' → e'.val ⊆ L' → e''.val ⊆ U' → C e e' e'' = c := by
  obtain ⟨N, M, P, hNMP⟩ := exists_mono_three_product_faces r s q m n p κ
  refine ⟨N, M, P, ?_⟩
  intro I _ J _ H _ K L U hK hL hU C
  let k : Fin N ↪o I := (Fin.castLEOrderEmb hK).trans (K.orderEmbOfFin rfl)
  let l : Fin M ↪o J := (Fin.castLEOrderEmb hL).trans (L.orderEmbOfFin rfl)
  let u : Fin P ↪o H := (Fin.castLEOrderEmb hU).trans (U.orderEmbOfFin rfl)
  obtain ⟨f, g, h, c, hc⟩ := hNMP (fun e e' e'' =>
    C (Face.map k.toEmbedding e) (Face.map l.toEmbedding e') (Face.map u.toEmbedding e''))
  let f' := f.trans k
  let g' := g.trans l
  let h' := h.trans u
  let K' := Finset.univ.map f'.toEmbedding
  let L' := Finset.univ.map g'.toEmbedding
  let U' := Finset.univ.map h'.toEmbedding
  refine ⟨K', L', U', ?_, ?_, ?_, ?_, ?_, ?_, c, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact K.orderEmbOfFin_mem rfl (Fin.castLE hK (f a))
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact L.orderEmbOfFin_mem rfl (Fin.castLE hL (g a))
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact U.orderEmbOfFin_mem rfl (Fin.castLE hU (h a))
  · simp only [K', Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · simp only [L', Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · simp only [U', Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro e e' e'' he he' he''
    obtain ⟨a, _, ha⟩ := Finset.subset_map_iff.mp he
    obtain ⟨b, _, hb⟩ := Finset.subset_map_iff.mp he'
    obtain ⟨c', _, hcc⟩ := Finset.subset_map_iff.mp he''
    have hac : a.card = r := by simpa only [ha, Finset.card_map] using e.property
    have hbc : b.card = s := by simpa only [hb, Finset.card_map] using e'.property
    have hccard : c'.card = q := by simpa only [hcc, Finset.card_map] using e''.property
    have heq : Face.map k.toEmbedding (Face.map f.toEmbedding ⟨a, hac⟩) = e := by
      rw [Face.map_comp]
      exact Subtype.ext ha.symm
    have heq' : Face.map l.toEmbedding (Face.map g.toEmbedding ⟨b, hbc⟩) = e' := by
      rw [Face.map_comp]
      exact Subtype.ext hb.symm
    have heq'' : Face.map u.toEmbedding (Face.map h.toEmbedding ⟨c', hccard⟩) = e'' := by
      rw [Face.map_comp]
      exact Subtype.ext hcc.symm
    rw [← heq, ← heq', ← heq'']
    exact hc ⟨a, hac⟩ ⟨b, hbc⟩ ⟨c', hccard⟩

end Ramsey

namespace Cherry.PairSystem

open WeightedKernel K5Averaging

variable {I : Type u} {X : Type v} [Fintype X]

theorem IntersectingLinks.restrict {A : PairSystem I X} {μ : X → ℝ}
    {K L M K' L' M' : Finset I} {Q R : I → I → X} {δ : ℝ}
    (h : A.IntersectingLinks μ K L M Q R δ)
    (hK : K' ⊆ K) (hL : L' ⊆ L) (hM : M' ⊆ M) :
    A.IntersectingLinks μ K' L' M' Q R δ :=
  fun l hl m hm => (h l (hL hl) m (hM hm)).restrict hK

theorem DisjointLinks.restrict {A : PairSystem I X} {μ : X → ℝ}
    {K L M K' L' M' : Finset I} {Q R : I → I → X} {δ : ℝ}
    (h : A.DisjointLinks μ K L M Q R δ)
    (hK : K' ⊆ K) (hL : L' ⊆ L) (hM : M' ⊆ M) :
    A.DisjointLinks μ K' L' M' Q R δ :=
  fun l hl m hm => (h l (hL hl) m (hM hm)).restrict hK

theorem IntersectingLinks.symm {A : PairSystem I X} {μ : X → ℝ}
    {K L M : Finset I} {Q R : I → I → X} {δ : ℝ}
    (h : A.IntersectingLinks μ K L M Q R δ) :
    A.IntersectingLinks μ K M L R Q δ :=
  fun m hm l hl => (h l hl m hm).symm

theorem IntersectingLinks.mono_threshold {A : PairSystem I X} {μ : X → ℝ}
    {K L M : Finset I} {Q R : I → I → X} {δ δ' : ℝ}
    (h : A.IntersectingLinks μ K L M Q R δ) (hδ : δ' ≤ δ) :
    A.IntersectingLinks μ K L M Q R δ' :=
  fun l hl m hm i hi j hj hij => hδ.trans (h l hl m hm i hi j hj hij)

theorem exists_bidirectional_link_holes (t : ℕ) {d error : ℝ}
    (hd : 0 < d) (hdone : d ≤ 1) (herror : 0 < error) :
    ∃ N M : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (μ : X → ℝ), Palette.IsProbabilityWeight μ →
      ∀ (A : PairSystem I X) (K L : Finset I) (Q : I → I → X),
      N ≤ K.card → M ≤ L.card → Disjoint K L →
      A.CompletionDense μ d → A.FreeFive →
      ∃ K' L' : Finset I, K' ⊆ K ∧ L' ⊆ L ∧ K'.card = t ∧ L'.card = t ∧
        (∀ l ∈ L', A.Hole μ K' (A.link Q l) error d) ∧
        (∀ k ∈ K', A.Hole μ L' (A.link (fun i j => Q j i) k) error d) := by
  obtain ⟨N₂, M₂, h₂⟩ := exists_link_holes.{u,v} t hd hdone herror
  obtain ⟨N, M, h₁⟩ := exists_link_holes.{u,v} (max N₂ M₂) hd hdone herror
  refine ⟨N, M, ?_⟩
  intro I instOrder X instFinite μ hμ A K L Q hK hL hKL hdense hfree
  obtain ⟨K₁, L₁, hK₁, hL₁, hcK₁, hcL₁, hholes₁⟩ :=
    h₁ I X μ hμ A K L Q hK hL hKL hdense hfree
  obtain ⟨L', K', hL', hK', hcL', hcK', hholes₂⟩ :=
    h₂ I X μ hμ A L₁ K₁ (fun i j => Q j i)
      (by rw [hcL₁]; exact Nat.le_max_left _ _)
      (by rw [hcK₁]; exact Nat.le_max_right _ _)
      (hKL.mono hK₁ hL₁).symm hdense hfree
  exact ⟨K', L', hK'.trans hK₁, hL'.trans hL₁, hcK', hcL',
    fun l hl => (hholes₁ l (hL' hl)).restrict hK', hholes₂⟩

/-- All six link families associated with a triple of transversals are holes. -/
def TripleLinkHoles (A : PairSystem I X) (μ : X → ℝ) (K L M : Finset I)
    (Q R S : I → I → X) (error width : ℝ) : Prop :=
  (∀ l ∈ L, A.Hole μ K (A.link Q l) error width) ∧
  (∀ k ∈ K, A.Hole μ L (A.link (fun i j => Q j i) k) error width) ∧
  (∀ m ∈ M, A.Hole μ K (A.link R m) error width) ∧
  (∀ k ∈ K, A.Hole μ M (A.link (fun i j => R j i) k) error width) ∧
  (∀ m ∈ M, A.Hole μ L (A.link S m) error width) ∧
  (∀ l ∈ L, A.Hole μ M (A.link (fun i j => S j i) l) error width)

theorem TripleLinkHoles.restrict {A : PairSystem I X} {μ : X → ℝ}
    {K L M K' L' M' : Finset I} {Q R S : I → I → X} {error width : ℝ}
    (h : A.TripleLinkHoles μ K L M Q R S error width)
    (hK : K' ⊆ K) (hL : L' ⊆ L) (hM : M' ⊆ M) :
    A.TripleLinkHoles μ K' L' M' Q R S error width :=
  ⟨fun l hl => (h.1 l (hL hl)).restrict hK,
   fun k hk => (h.2.1 k (hK hk)).restrict hL,
   fun m hm => (h.2.2.1 m (hM hm)).restrict hK,
   fun k hk => (h.2.2.2.1 k (hK hk)).restrict hM,
   fun m hm => (h.2.2.2.2.1 m (hM hm)).restrict hL,
   fun l hl => (h.2.2.2.2.2 l (hL hl)).restrict hM⟩

theorem exists_three_link_holes (t : ℕ) {d error : ℝ}
    (hd : 0 < d) (hdone : d ≤ 1) (herror : 0 < error) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (μ : X → ℝ), Palette.IsProbabilityWeight μ →
      ∀ (A : PairSystem I X) (K L M : Finset I) (Q R S : I → I → X),
      N ≤ K.card → N ≤ L.card → N ≤ M.card →
      Disjoint K L → Disjoint K M → Disjoint L M →
      A.CompletionDense μ d → A.FreeFive →
      ∃ K' L' M' : Finset I,
        K' ⊆ K ∧ L' ⊆ L ∧ M' ⊆ M ∧
        K'.card = t ∧ L'.card = t ∧ M'.card = t ∧
        A.TripleLinkHoles μ K' L' M' Q R S error d := by
  obtain ⟨Ns, Ms, hs⟩ := exists_bidirectional_link_holes.{u,v} t hd hdone herror
  let u := max t (max Ns Ms)
  obtain ⟨Nr, Mr, hr⟩ := exists_bidirectional_link_holes.{u,v} u hd hdone herror
  let v := max u (max Nr Mr)
  obtain ⟨Nq, Mq, hq⟩ := exists_bidirectional_link_holes.{u,v} v hd hdone herror
  refine ⟨max Nq (max Mq Mr), ?_⟩
  intro I instOrder X instFinite μ hμ A K L M Q R S hK hL hM hKL hKM hLM hdense hfree
  obtain ⟨K₁, L₁, hK₁, hL₁, hcK₁, hcL₁, hQK, hQL⟩ :=
    hq I X μ hμ A K L Q (by omega) (by omega) hKL hdense hfree
  obtain ⟨K₂, M₂, hK₂, hM₂, hcK₂, hcM₂, hRK, hRM⟩ :=
    hr I X μ hμ A K₁ M R (by rw [hcK₁]; dsimp [v]; omega)
      (by omega) (hKM.mono_left hK₁) hdense hfree
  obtain ⟨L', M', hL', hM', hcL', hcM', hSL, hSM⟩ :=
    hs I X μ hμ A L₁ M₂ S (by rw [hcL₁]; dsimp [v, u]; omega)
      (by rw [hcM₂]; dsimp [u]; omega) (hLM.mono hL₁ hM₂) hdense hfree
  obtain ⟨K', hK', hcK'⟩ :=
    Finset.exists_subset_card_eq (show t ≤ K₂.card by rw [hcK₂]; exact Nat.le_max_left _ _)
  refine ⟨K', L', M', hK'.trans (hK₂.trans hK₁), hL'.trans hL₁,
    hM'.trans hM₂, hcK', hcL', hcM', ?_⟩
  exact ⟨fun l hl => (hQK l (hL' hl)).restrict (hK'.trans hK₂),
    fun k hk => (hQL k (hK₂ (hK' hk))).restrict hL',
    fun m hm => (hRK m (hM' hm)).restrict hK',
    fun k hk => (hRM k (hK' hk)).restrict hM', hSL, hSM⟩

/-- The two link families are uniformly intersecting or uniformly disjoint. -/
def HomogeneousLinks (A : PairSystem I X) (μ : X → ℝ) (K L M : Finset I)
    (Q R : I → I → X) (δ : ℝ) : Prop :=
  A.IntersectingLinks μ K L M Q R δ ∨ A.DisjointLinks μ K L M Q R δ

theorem HomogeneousLinks.restrict {A : PairSystem I X} {μ : X → ℝ}
    {K L M K' L' M' : Finset I} {Q R : I → I → X} {δ : ℝ}
    (h : A.HomogeneousLinks μ K L M Q R δ)
    (hK : K' ⊆ K) (hL : L' ⊆ L) (hM : M' ⊆ M) :
    A.HomogeneousLinks μ K' L' M' Q R δ :=
  h.imp (fun h => h.restrict hK hL hM) (fun h => h.restrict hK hL hM)

theorem exists_homogeneous_links (t : ℕ) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ) (δ : ℝ)
      (K L M : Finset I) (Q R : I → I → X),
      N ≤ K.card → N ≤ L.card → N ≤ M.card →
      ∃ K' L' M' : Finset I,
        K' ⊆ K ∧ L' ⊆ L ∧ M' ⊆ M ∧
        K'.card = t ∧ L'.card = t ∧ M'.card = t ∧
        A.HomogeneousLinks μ K' L' M' Q R δ := by
  obtain ⟨Nk, Nl, Nm, hRamsey⟩ :=
    Ramsey.exists_mono_three_product_subsets 2 1 1 t t t Bool
  refine ⟨max Nk (max Nl Nm), ?_⟩
  intro I instOrder X instFinite A μ δ K L M Q R hK hL hM
  let C : Face 2 I → Face 1 I → Face 1 I → Bool := fun e l m =>
    decide (δ ≤ mass μ
      ((A.link Q (l.val.orderEmbOfFin l.property 0)).faceSet e ∩
        (A.link R (m.val.orderEmbOfFin m.property 0)).faceSet e))
  obtain ⟨K', L', M', hK', hL', hM', hcK', hcL', hcM', c, hc⟩ :=
    hRamsey I I I K L M (by omega) (by omega) (by omega) C
  refine ⟨K', L', M', hK', hL', hM', hcK', hcL', hcM', ?_⟩
  have hpair (l : I) (hl : l ∈ L') (m : I) (hm : m ∈ M')
      (i j : I) (hi : i ∈ K') (hj : j ∈ K') (hij : i ≠ j) :
      decide (δ ≤ mass μ (A.link Q l i j ∩ A.link R m i j)) = c := by
    let e : Face 2 I := ⟨{i, j}, by simp [hij]⟩
    let a : Face 1 I := ⟨{l}, by simp⟩
    let b : Face 1 I := ⟨{m}, by simp⟩
    have he : e.val ⊆ K' := by
      simpa only [e, Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi hj
    have ha : a.val ⊆ L' := Finset.singleton_subset_iff.mpr hl
    have hb : b.val ⊆ M' := Finset.singleton_subset_iff.mpr hm
    have ha0 : a.val.orderEmbOfFin a.property 0 = l := by
      simpa only [a, Finset.mem_singleton] using a.val.orderEmbOfFin_mem a.property 0
    have hb0 : b.val.orderEmbOfFin b.property 0 = m := by
      simpa only [b, Finset.mem_singleton] using b.val.orderEmbOfFin_mem b.property 0
    have h := hc e a b he ha hb
    change decide (δ ≤ mass μ
      ((A.link Q (a.val.orderEmbOfFin a.property 0)).faceSet e ∩
        (A.link R (b.val.orderEmbOfFin b.property 0)).faceSet e)) = c at h
    rw [ha0, hb0, (A.link Q l).faceSet_eq e i j rfl,
      (A.link R m).faceSet_eq e i j rfl] at h
    exact h
  cases c with
  | false =>
    right
    intro l hl m hm i hi j hj hij
    exact lt_of_not_ge (of_decide_eq_false (hpair l hl m hm i j hi hj hij))
  | true =>
    left
    intro l hl m hm i hi j hj hij
    exact of_decide_eq_true (hpair l hl m hm i j hi hj hij)

/-- Every pair has homogeneous links and at least two pairs have disjoint
links.  This formulation is preserved even when restricting to empty or
singleton sets; on nondegenerate blocks it says that at most one pair
has intersecting links. -/
def LinkClassification (A : PairSystem I X) (μ : X → ℝ) (K L M : Finset I)
    (Q R S : I → I → X) (δ : ℝ) : Prop :=
  A.HomogeneousLinks μ K L M Q R δ ∧
  A.HomogeneousLinks μ L K M (fun i j => Q j i) S δ ∧
  A.HomogeneousLinks μ M K L (fun i j => R j i) (fun i j => S j i) δ ∧
  ((A.DisjointLinks μ K L M Q R δ ∧
      A.DisjointLinks μ L K M (fun i j => Q j i) S δ) ∨
   (A.DisjointLinks μ K L M Q R δ ∧
      A.DisjointLinks μ M K L (fun i j => R j i) (fun i j => S j i) δ) ∨
   (A.DisjointLinks μ L K M (fun i j => Q j i) S δ ∧
      A.DisjointLinks μ M K L (fun i j => R j i) (fun i j => S j i) δ))

theorem LinkClassification.restrict {A : PairSystem I X} {μ : X → ℝ}
    {K L M K' L' M' : Finset I} {Q R S : I → I → X} {δ : ℝ}
    (h : A.LinkClassification μ K L M Q R S δ)
    (hK : K' ⊆ K) (hL : L' ⊆ L) (hM : M' ⊆ M) :
    A.LinkClassification μ K' L' M' Q R S δ := by
  refine ⟨h.1.restrict hK hL hM, h.2.1.restrict hL hK hM,
    h.2.2.1.restrict hM hK hL, ?_⟩
  rcases h.2.2.2 with h | h | h
  · exact Or.inl ⟨h.1.restrict hK hL hM, h.2.restrict hL hK hM⟩
  · exact Or.inr (Or.inl ⟨h.1.restrict hK hL hM, h.2.restrict hM hK hL⟩)
  · exact Or.inr (Or.inr ⟨h.1.restrict hL hK hM, h.2.restrict hM hK hL⟩)

omit [Fintype X] in
theorem Inhabited.swap_last {A : PairSystem I X} {K L M : Finset I}
    {Q R S : I → I → X} (h : A.Inhabited K L M Q R S) :
    A.Inhabited K M L R Q (fun i j => S j i) := by
  intro k hk m hm l hl
  exact (A.swap_last k l m (Q k l) (R k m) (S l m)).mp (h k hk l hl m hm)

omit [Fintype X] in
theorem Inhabited.cycle {A : PairSystem I X} {K L M : Finset I}
    {Q R S : I → I → X} (h : A.Inhabited K L M Q R S) :
    A.Inhabited L M K S (fun i j => Q j i) (fun i j => R j i) := by
  intro l hl m hm k hk
  exact (A.cycle k l m (Q k l) (R k m) (S l m)).mp (h k hk l hl m hm)

theorem exists_classified_links (t : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), Palette.IsProbabilityWeight μ →
      ∀ (K L M : Finset I) (Q R S : I → I → X),
      N ≤ K.card → N ≤ L.card → N ≤ M.card →
      Disjoint K L → Disjoint K M → Disjoint L M →
      A.Inhabited K L M Q R S → A.FreeFive →
      ∃ K' L' M' : Finset I,
        K' ⊆ K ∧ L' ⊆ L ∧ M' ⊆ M ∧
        K'.card = t ∧ L'.card = t ∧ M'.card = t ∧
        A.LinkClassification μ K' L' M' Q R S δ := by
  let δ₀ := min δ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ (by norm_num)
  obtain ⟨N₀, _, hforce⟩ := exists_order_two_intersecting_links.{u,v} hδ₀ (min_le_right _ _)
  let s := max t N₀
  obtain ⟨N₃, h₃⟩ := exists_homogeneous_links.{u,v} s
  let s₂ := max s N₃
  obtain ⟨N₂, h₂⟩ := exists_homogeneous_links.{u,v} s₂
  let s₁ := max s₂ N₂
  obtain ⟨N₁, h₁⟩ := exists_homogeneous_links.{u,v} s₁
  refine ⟨N₁, ?_⟩
  intro I instOrder X instFinite A μ hμ K L M Q R S hK hL hM hKL hKM hLM hinh hfree
  obtain ⟨K₁, L₁, M₁, hK₁, hL₁, hM₁, hcK₁, hcL₁, hcM₁, hQR₁⟩ :=
    h₁ I X A μ δ K L M Q R hK hL hM
  obtain ⟨L₂, K₂, M₂, hL₂, hK₂, hM₂, hcL₂, hcK₂, hcM₂, hQS₂⟩ :=
    h₂ I X A μ δ L₁ K₁ M₁ (fun i j => Q j i) S
      (by rw [hcL₁]; exact Nat.le_max_right _ _)
      (by rw [hcK₁]; exact Nat.le_max_right _ _)
      (by rw [hcM₁]; exact Nat.le_max_right _ _)
  obtain ⟨M₃, K₃, L₃, hM₃, hK₃, hL₃, hcM₃, hcK₃, hcL₃, hRS⟩ :=
    h₃ I X A μ δ M₂ K₂ L₂ (fun i j => R j i) (fun i j => S j i)
      (by rw [hcM₂]; exact Nat.le_max_right _ _)
      (by rw [hcK₂]; exact Nat.le_max_right _ _)
      (by rw [hcL₂]; exact Nat.le_max_right _ _)
  have hK₃K := hK₃.trans (hK₂.trans hK₁)
  have hL₃L := hL₃.trans (hL₂.trans hL₁)
  have hM₃M := hM₃.trans (hM₂.trans hM₁)
  have hQR := hQR₁.restrict (hK₃.trans hK₂) (hL₃.trans hL₂) (hM₃.trans hM₂)
  have hQS := hQS₂.restrict hL₃ hK₃ hM₃
  have hKL₃ := hKL.mono hK₃K hL₃L
  have hKM₃ := hKM.mono hK₃K hM₃M
  have hLM₃ := hLM.mono hL₃L hM₃M
  have hinh₃ := hinh.restrict hK₃K hL₃L hM₃M
  have hnK : N₀ ≤ K₃.card := by rw [hcK₃]; exact Nat.le_max_right _ _
  have hnL : N₀ ≤ L₃.card := by rw [hcL₃]; exact Nat.le_max_right _ _
  have hnM : N₀ ≤ M₃.card := by rw [hcM₃]; exact Nat.le_max_right _ _
  have hnot₁ (h₁ : A.IntersectingLinks μ K₃ L₃ M₃ Q R δ)
      (h₂ : A.IntersectingLinks μ L₃ K₃ M₃ (fun i j => Q j i) S δ) : False := by
    exact hfree (hforce I X A μ hμ K₃ L₃ M₃ Q R S hnK hnL hnM hKL₃ hKM₃ hLM₃
      hinh₃ (h₁.mono_threshold (min_le_left _ _)) (h₂.mono_threshold (min_le_left _ _)))
  have hnot₂ (h₁ : A.IntersectingLinks μ K₃ L₃ M₃ Q R δ)
      (h₂ : A.IntersectingLinks μ M₃ K₃ L₃ (fun i j => R j i) (fun i j => S j i) δ) :
      False := by
    exact hfree (hforce I X A μ hμ K₃ M₃ L₃ R Q (fun i j => S j i)
      hnK hnM hnL hKM₃ hKL₃ hLM₃.symm hinh₃.swap_last
      (h₁.symm.mono_threshold (min_le_left _ _)) (h₂.mono_threshold (min_le_left _ _)))
  have hnot₃ (h₁ : A.IntersectingLinks μ L₃ K₃ M₃ (fun i j => Q j i) S δ)
      (h₂ : A.IntersectingLinks μ M₃ K₃ L₃ (fun i j => R j i) (fun i j => S j i) δ) :
      False := by
    exact hfree (hforce I X A μ hμ L₃ M₃ K₃ S (fun i j => Q j i) (fun i j => R j i)
      hnL hnM hnK hLM₃ hKL₃.symm hKM₃.symm hinh₃.cycle
      (h₁.symm.mono_threshold (min_le_left _ _)) (h₂.symm.mono_threshold (min_le_left _ _)))
  have hclass : A.LinkClassification μ K₃ L₃ M₃ Q R S δ := by
    refine ⟨hQR, hQS, hRS, ?_⟩
    unfold HomogeneousLinks at hQR hQS hRS
    tauto
  obtain ⟨K', hK', hcK'⟩ := Finset.exists_subset_card_eq
    (show t ≤ K₃.card by rw [hcK₃]; exact Nat.le_max_left _ _)
  obtain ⟨L', hL', hcL'⟩ := Finset.exists_subset_card_eq
    (show t ≤ L₃.card by rw [hcL₃]; exact Nat.le_max_left _ _)
  obtain ⟨M', hM', hcM'⟩ := Finset.exists_subset_card_eq
    (show t ≤ M₃.card by rw [hcM₃]; exact Nat.le_max_left _ _)
  exact ⟨K', L', M', hK'.trans hK₃K, hL'.trans hL₃L, hM'.trans hM₃M,
    hcK', hcL', hcM', hclass.restrict hK' hL' hM'⟩

/-- Simultaneous link-hole and link-classification preprocessing for an
inhabited triple.  This is the full weighted finite Corollary 4.8. -/
theorem exists_preprocessed_links (t : ℕ) {δ d error : ℝ}
    (hδ : 0 < δ) (hd : 0 < d) (hdone : d ≤ 1) (herror : 0 < error) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), Palette.IsProbabilityWeight μ →
      ∀ (K L M : Finset I) (Q R S : I → I → X),
      N ≤ K.card → N ≤ L.card → N ≤ M.card →
      Disjoint K L → Disjoint K M → Disjoint L M →
      A.Inhabited K L M Q R S → A.CompletionDense μ d → A.FreeFive →
      ∃ K' L' M' : Finset I,
        K' ⊆ K ∧ L' ⊆ L ∧ M' ⊆ M ∧
        K'.card = t ∧ L'.card = t ∧ M'.card = t ∧
        A.TripleLinkHoles μ K' L' M' Q R S error d ∧
        A.LinkClassification μ K' L' M' Q R S δ := by
  obtain ⟨N₀, hclass⟩ := exists_classified_links.{u,v} t hδ
  obtain ⟨N, hholes⟩ := exists_three_link_holes.{u,v} N₀ hd hdone herror
  refine ⟨N, ?_⟩
  intro I instOrder X instFinite A μ hμ K L M Q R S hK hL hM hKL hKM hLM hinh hdense hfree
  obtain ⟨K₁, L₁, M₁, hK₁, hL₁, hM₁, hcK₁, hcL₁, hcM₁, hholes₁⟩ :=
    hholes I X μ hμ A K L M Q R S hK hL hM hKL hKM hLM hdense hfree
  obtain ⟨K', L', M', hK', hL', hM', hcK', hcL', hcM', hclass'⟩ :=
    hclass I X A μ hμ K₁ L₁ M₁ Q R S (by omega) (by omega) (by omega)
      (hKL.mono hK₁ hL₁) (hKM.mono hK₁ hM₁) (hLM.mono hL₁ hM₁)
      (hinh.restrict hK₁ hL₁ hM₁) hfree
  exact ⟨K', L', M', hK'.trans hK₁, hL'.trans hL₁, hM'.trans hM₁,
    hcK', hcL', hcM', hholes₁.restrict hK' hL' hM', hclass'⟩

end Cherry.PairSystem
end SingletonTransfer
