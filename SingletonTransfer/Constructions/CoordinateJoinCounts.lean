module

public import SingletonTransfer.Constructions.CoordinateJoin
public import SingletonTransfer.Hypergraph.OneFreeCoordinate

/-! # Exact finite losses in the one-free-coordinate join -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoordinateJoin

open TestSystem
open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u

variable {k q t : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def rootPrefixes (f : Fin k) (K : Finset (OtherPositions f → Vertex V q t)) :
    Finset (OtherPositions f → Vertex V q t) :=
  K.filter fun x => ∃ a : Fin q, ∀ i, color (x i) = some a

def rootTuples (D : Finset (Fin k → Vertex V q t)) : Finset (Fin k → Vertex V q t) :=
  D.filter fun x => ∃ a : Fin q, ∀ i, color (x i) = some a

def collisionTuples (k : ℕ) (W : Type*) [Fintype W] [DecidableEq W] :
    Finset (Fin k → W) := Finset.univ.filter fun x => ¬ Function.Injective x

theorem card_root_vertices (a : Fin q) :
    ((Finset.univ : Finset (Vertex V q t)).filter fun v => color v = some a).card = t := by
  have hset : (Finset.univ : Finset (Vertex V q t)).filter (fun v => color v = some a) =
      (Finset.univ : Finset (Fin t)).image (fun j => Sum.inr (a, j)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    cases v with
    | inl v => simp [color]
    | inr p => simp [color, Prod.ext_iff, eq_comm]
  rw [hset, Finset.card_image_of_injective]
  · exact Fintype.card_fin t
  · intro i j h
    exact congrArg Prod.snd (Sum.inr_injective h)

/-- Each monochromatic independent-prefix assignment has at most `t`
completions that remain inside that independent part. -/
theorem card_rootTuples_le (f : Fin k) (i₀ : OtherPositions f)
    (D : Finset (Fin k → Vertex V q t)) (K : Finset (OtherPositions f → Vertex V q t))
    (hDK : ∀ x ∈ D, (fun i : OtherPositions f => x i.val) ∈ K) :
    (rootTuples D).card ≤ t * (rootPrefixes f K).card := by
  let π : (Fin k → Vertex V q t) → (OtherPositions f → Vertex V q t) :=
    fun x i => x i.val
  have hmap : (rootTuples D : Set (Fin k → Vertex V q t)).MapsTo π (rootPrefixes f K) := by
    intro x hx
    obtain ⟨hxd, a, ha⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hDK x hxd, ⟨a, fun i => ha i.val⟩⟩
  have hfiber (y : OtherPositions f → Vertex V q t) (hy : y ∈ rootPrefixes f K) :
      ((rootTuples D).filter fun x => π x = y).card ≤ t := by
    obtain ⟨_, a, ha⟩ := Finset.mem_filter.mp hy
    apply le_trans (b := ((Finset.univ : Finset (Vertex V q t)).filter
      fun v => color v = some a).card) ?_ (card_root_vertices a).le
    apply Finset.card_le_card_of_injOn (fun x => x f)
    · intro x hx
      obtain ⟨hxr, hxy⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, b, hb⟩ := Finset.mem_filter.mp hxr
      have hab : b = a := by
        apply Option.some.inj
        calc
          some b = color (x i₀.val) := (hb i₀.val).symm
          _ = color (y i₀) := congrArg color (congrFun hxy i₀)
          _ = some a := ha i₀
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hab] using hb f⟩
    · intro x hx z hz hfree
      have hxy := (Finset.mem_filter.mp hx).2
      have hzy := (Finset.mem_filter.mp hz).2
      funext i
      by_cases hi : i = f
      · simpa [hi] using hfree
      · exact (congrFun hxy ⟨i, hi⟩).trans (congrFun hzy ⟨i, hi⟩).symm
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _y ∈ rootPrefixes f K, t := Finset.sum_le_sum hfiber
    _ = _ := by simp [Nat.mul_comm]

theorem mem_prefixDomain_pull_data {S : TestSystem k} (Q : Relations S (Vertex V q t))
    (f : Fin k) (hf : Avoids S f) (x : OtherPositions f → V) :
    x ∈ prefixDomain S (Q.pull Sum.inl) f hf ↔
      (Sum.inl ∘ x : OtherPositions f → Vertex V q t) ∈ prefixDomain S Q f hf := by
  simp only [mem_prefixDomain, mem_pull, Function.comp_def]

/-- The data prefixes and the monochromatic independent prefixes are disjoint
subsets of the true test-prefix domain. -/
theorem prefix_card_data_add_roots_le {S : TestSystem k}
    (Q : Relations S (Vertex V q t)) (f : Fin k) (hf : Avoids S f)
    (i₀ : OtherPositions f) :
    (prefixDomain S (Q.pull Sum.inl) f hf).card +
      (rootPrefixes f (prefixDomain S Q f hf)).card ≤
        (prefixDomain S Q f hf).card := by
  let A := (prefixDomain S (Q.pull Sum.inl) f hf).image
    (fun x => (Sum.inl ∘ x : OtherPositions f → Vertex V q t))
  let B := rootPrefixes f (prefixDomain S Q f hf)
  have hA : A ⊆ prefixDomain S Q f hf := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_prefixDomain_pull_data Q f hf y).mp hy
  have hB : B ⊆ prefixDomain S Q f hf := Finset.filter_subset _ _
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxb
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, a, ha⟩ := Finset.mem_filter.mp hxb
    have h := ha i₀
    simp [color] at h
  have hcard : A.card = (prefixDomain S (Q.pull Sum.inl) f hf).card := by
    apply Finset.card_image_of_injective
    intro x y h
    funext i
    exact Sum.inl_injective (congrFun h i)
  calc
    _ = A.card + B.card := by rw [hcard]
    _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdis).symm
    _ ≤ _ := Finset.card_le_card (Finset.union_subset hA hB)

/-- Every missing test tuple is accounted for by a collision, a missing data
edge, or a tuple wholly inside one independent part. -/
theorem test_domain_card_le (G : KGraph k V) {S : TestSystem k}
    (Q : Relations S (Vertex V q t)) (f : Fin k) (hf : Avoids S f)
    (i₀ : OtherPositions f) :
    (domain S Q).card ≤ edgeCount (graph G q t) S Q +
      (collisionTuples k (Vertex V q t)).card +
      ((domain S (Q.pull Sum.inl)).card - edgeCount G S (Q.pull Sum.inl)) +
      t * (rootPrefixes f (prefixDomain S Q f hf)).card := by
  let D := domain S Q
  let E := D.filter fun x => x ∈ (graph G q t).toPalette.tuples
  let B := (domain S (Q.pull Sum.inl)).filter fun x => x ∉ G.toPalette.tuples
  let B' : Finset (Fin k → Vertex V q t) := B.image (fun x => Sum.inl ∘ x)
  let R := rootTuples D
  let C := collisionTuples k (Vertex V q t)
  have hsub : D ⊆ ((E ∪ C) ∪ B') ∪ R := by
    intro x hx
    by_cases hxe : x ∈ (graph G q t).toPalette.tuples
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxe⟩)))
    by_cases hxi : Function.Injective x
    · have hnotmixed : ¬ Mixed x := by
        intro hm
        apply hxe
        rw [toPalette_graph, mem_palette]
        exact ⟨hxi, Or.inr hm⟩
      have hcolor (i : Fin k) : color (x i) = color (x f) := by
        by_contra hn
        exact hnotmixed ⟨i, f, hn⟩
      cases hxf : x f with
      | inl v =>
        have hex (i : Fin k) : ∃ y : V, x i = Sum.inl y := by
          cases hxi : x i with
          | inl y => exact ⟨y, rfl⟩
          | inr p => have h := hcolor i; simp [hxf, hxi, color] at h
        choose y hy using hex
        have hxy : x = Sum.inl ∘ y := funext hy
        have hyd : y ∈ domain S (Q.pull Sum.inl) := by
          apply (mem_domain_pull Q Sum.inl y).mpr
          simpa only [← hxy] using hx
        have hye : y ∉ G.toPalette.tuples := by
          intro he
          exact hxe (hxy ▸ (mem_graph_data_tuple G y).mpr he)
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyd, hye⟩, hxy.symm⟩))
      | inr p =>
        apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨hx, ⟨p.1, fun i => by
          simpa only [hxf, color] using hcolor i⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩)))
  have hB : B'.card = (domain S (Q.pull Sum.inl)).card - edgeCount G S (Q.pull Sum.inl) := by
    have hcard : B'.card = B.card := by
      apply Finset.card_image_of_injective
      intro x y h
      funext i
      exact Sum.inl_injective (congrFun h i)
    rw [hcard]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := domain S (Q.pull Sum.inl)) (fun x => x ∈ G.toPalette.tuples)
    change _ + B.card = _ at hsplit
    change B.card = _
    unfold edgeCount
    omega
  have hR : R.card ≤ t * (rootPrefixes f (prefixDomain S Q f hf)).card := by
    apply card_rootTuples_le f i₀
    intro x hx
    change x ∈ domain S Q at hx
    rw [domain_eq_cylinder Q f hf] at hx
    exact (mem_cylinder.mp hx).2
  have hcard := Finset.card_le_card hsub
  have h₁ := Finset.card_union_le ((E ∪ C) ∪ B') R
  have h₂ := Finset.card_union_le (E ∪ C) B'
  have h₃ := Finset.card_union_le E C
  change D.card ≤ E.card + C.card + _ + _
  omega

end SingletonTransfer.CoordinateJoin
