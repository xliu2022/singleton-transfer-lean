module

public import SingletonTransfer.Density.HypergraphSupersaturation
public import SingletonTransfer.Theorems.BlowupSupersaturation
public import SingletonTransfer.Density.OrdinaryUpper

/-!
# Cleaning embedding-free hypergraphs into homomorphism-free hypergraphs

This is the finite form of Lemma 2.2 of the extremal-structure manuscript.
The proof uses actual blowup supersaturation and actual edge removal.  It does
not assume a hypergraph limit representation theorem.  The finite catalogue
retains the whole vertex image of each homomorphism, including isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {U : Type u} {V : Type v}
  [Fintype U] [DecidableEq U] [DecidableEq V]

/-- The full vertex image of a homomorphism, including images of isolates. -/
def Hom.vertexImage {F : KGraph k U} {G : KGraph k V} (f : Hom F G) : Finset V :=
  Finset.univ.image f

omit [DecidableEq U] in
theorem Hom.card_vertexImage_le {F : KGraph k U} {G : KGraph k V} (f : Hom F G) :
    f.vertexImage.card ≤ Fintype.card U := by
  simpa only [Hom.vertexImage, Finset.card_univ] using
    (Finset.card_image_le (s := (Finset.univ : Finset U)) (f := (fun x => f x)))

/-- A homomorphism factors through the induced graph on its full image. -/
def Hom.toVertexImage {F : KGraph k U} {G : KGraph k V} (f : Hom F G) :
    Hom F (G.induce f.vertexImage) where
  toFun x := ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
  map_edge := by
    intro e he
    rw [mem_edges_induce, Finset.image_image]
    exact f.map_edge e he

variable {ι : Type u} {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- A finite labelled catalogue of hosts of order at most `h` which receive a
forbidden homomorphism.  Surjectivity is not needed: taking all such hosts
gives the same homomorphism-free class. -/
def HomImageIndex (F : ∀ i, KGraph k (C i)) (h : ℕ) :=
  {Q : (Σ m : Fin (h + 1), KGraph k (Fin m.val)) //
    ∃ i, Nonempty (Hom (F i) Q.2)}

instance (F : ∀ i, KGraph k (C i)) (h : ℕ) : Fintype (HomImageIndex F h) := by
  unfold HomImageIndex
  infer_instance

def homImageFamily (F : ∀ i, KGraph k (C i)) (h : ℕ)
    (j : HomImageIndex F h) : KGraph k (Fin j.val.1.val) := j.val.2

omit [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem homImageFamily_edges_nonempty (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (h : ℕ) (j : HomImageIndex F h) :
    (homImageFamily F h j).edges.Nonempty := by
  obtain ⟨i, ⟨f⟩⟩ := j.property
  obtain ⟨e, he⟩ := hF i
  exact ⟨e.image f, f.map_edge e he⟩

omit [∀ i, DecidableEq (C i)] in
/-- The bounded finite catalogue describes exactly forbidden-homomorphism
avoidance on every host, and places no lower bound on the host order. -/
theorem homFreeFamily_iff_free_homImageFamily
    (F : ∀ i, KGraph k (C i)) {h : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    {W : Type w} [DecidableEq W] (G : KGraph k W) :
    HomFreeFamily F G ↔ FreeFamily (homImageFamily F h) G := by
  constructor
  · intro hG j ⟨e⟩
    obtain ⟨i, ⟨f⟩⟩ := j.property
    exact hG i ⟨e.toHom.comp f⟩
  · intro hG i ⟨f⟩
    let S := f.vertexImage
    let m := Fintype.card S
    have hm : m ≤ h := by
      simpa only [m, Fintype.card_coe] using
        f.card_vertexImage_le.trans (hsize i)
    let a : Fin (h + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    let e := Fintype.equivFin S
    let Q := (G.induce S).relabel e
    let fQ : Hom (F i) Q :=
      ((G.induce S).relabelEmbedding e).toHom.comp f.toVertexImage
    let j : HomImageIndex F h := ⟨⟨a, Q⟩, ⟨i, ⟨fQ⟩⟩⟩
    exact hG j ⟨(G.induceEmbedding S).comp
      ((G.induce S).relabelInverseEmbedding e)⟩

/-- If `F` maps to `Q`, embedding-free hosts for `F` have arbitrarily small
labelled-copy density of `Q`.  This follows from finite blowup supersaturation,
with all clone vertices retained. -/
theorem eventually_copyCount_small_of_hom
    {W : Type w} [Fintype W] [DecidableEq W]
    (F : KGraph k W) {m : ℕ} (Q : KGraph k (Fin m))
    (f : Hom F Q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ G : KGraph k (Fin n), G.Free F →
        ((embeddingFunctions Q G).card : ℝ) < δ * (n : ℝ) ^ m := by
  let L := max 1 (Fintype.card W)
  have hL : 0 < L := (by decide : 0 < 1).trans_le (le_max_left _ _)
  obtain ⟨ρ, hρ, N, hN, hcopy⟩ := exists_blowup_copy_density Q L hL hδ
  obtain ⟨e⟩ := f.nonempty_embedding_blowup (le_max_right 1 (Fintype.card W))
  refine ⟨N, hN, ?_⟩
  intro n hn G hG
  by_contra hsmall
  have hlarge := hcopy n hn G (le_of_not_gt hsmall)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  have hpos : (0 : ℝ) < ((embeddingFunctions (Q.blowup L) G).card : ℝ) :=
    (mul_pos hρ (pow_pos hnpos _)).trans_le hlarge
  obtain ⟨g, hg⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  exact hG ⟨(embeddingOfMem hg).comp e⟩

/-- Uniform finite cleanup: every sufficiently large embedding-free host can
be made homomorphism-free by deleting at most `ε n^k` edges.  All parameters
precede the host, and the output has precisely the same vertex set. -/
theorem exists_homFree_subgraph_of_freeFamily [Fintype ι]
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n),
      FreeFamily F G → ∃ B : KGraph k (Fin n),
        B.edges ⊆ G.edges ∧ HomFreeFamily F B ∧
          ((G.edges \ B.edges).card : ℝ) ≤ ε * (n : ℝ) ^ k := by
  classical
  let h := Finset.univ.sup (fun i => Fintype.card (C i))
  have hsize (i : ι) : Fintype.card (C i) ≤ h :=
    Finset.le_sup (f := fun i => Fintype.card (C i)) (Finset.mem_univ i)
  let Q := homImageFamily F h
  obtain ⟨δ, hδ, N₀, hrem⟩ :=
    familyRemoval Q hk (homImageFamily_edges_nonempty F hF h) ε hε
  have hsmall (j : HomImageIndex F h) :
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n),
        FreeFamily F G → ((embeddingFunctions (Q j) G).card : ℝ) ≤
          δ * (n : ℝ) ^ Fintype.card (Fin j.val.1.val) := by
    obtain ⟨i, ⟨f⟩⟩ := j.property
    obtain ⟨N, _, hN⟩ := eventually_copyCount_small_of_hom (F i) (Q j) f hδ
    exact ⟨N, fun n hn G hG => by
      simpa only [Fintype.card_fin] using (hN n hn G (hG i)).le⟩
  choose N hN using hsmall
  refine ⟨max N₀ (∑ j, N j), ?_⟩
  intro n hn G hG
  obtain ⟨B, hsub, hfree, hcost⟩ := hrem n ((le_max_left _ _).trans hn) G
    (fun j => hN j n ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans ((le_max_right _ _).trans hn)) G hG)
  exact ⟨B, hsub, (homFreeFamily_iff_free_homImageFamily F hsize B).mpr hfree, hcost⟩

end SingletonTransfer.KGraph
