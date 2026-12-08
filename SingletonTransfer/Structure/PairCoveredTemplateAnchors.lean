module

public import SingletonTransfer.Structure.TemplateEdit
public import SingletonTransfer.Palette.OptimalSupport

/-!
# Exact anchor recovery for actual pair-covered finite templates

An anchor is an actual homomorphism from the finite supporting graph.
Pair coverage makes every self-homomorphism an automorphism. The positive
link tests against the anchors then identify the unique original class.
In particular the construction reconstructs every actual template clone
exactly, including arbitrary repeated labels and anchor vertices themselves.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.PairCoveredTemplate

open KGraph Palette

attribute [local instance] Classical.propDecidable

universe u v
variable {k m : ℕ} {V : Type u} {U : Type v}
  [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

omit [Fintype V] [DecidableEq U] in
theorem mem_clone_iff_image_of_card_le (G : KGraph k V) (f : U → V)
    (s : Finset U) (hs : s.card ≤ k) :
    s ∈ (G.clone f).edges ↔ s.image f ∈ G.edges := by
  rw [KGraph.mem_clone]
  constructor
  · exact And.right
  · intro h
    refine ⟨le_antisymm hs ?_, h⟩
    rw [← G.uniform _ h]
    exact Finset.card_image_le

omit [Fintype V] [Fintype U] [DecidableEq U] in
def Witness (P : KGraph k (Fin m)) (G : KGraph k V) (a : Fin m → V) : Prop :=
  ∀ e ∈ P.edges, e.image a ∈ G.edges

omit [Fintype V] [Fintype U] [DecidableEq U] in
def witnessHom (P : KGraph k (Fin m)) (G : KGraph k V) (a : Fin m → V)
    (ha : Witness P G a) : KGraph.Hom P G := ⟨a, ha⟩

omit [Fintype V] [Fintype U] [DecidableEq U] in
def Compatible (P : KGraph k (Fin m)) (G : KGraph k V)
    (a : Fin m → V) (v : V) (i : Fin m) : Prop :=
  ∀ e ∈ P.edges, i ∈ e → insert v ((e.erase i).image a) ∈ G.edges

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
def labelOf (i₀ : Fin m) (p : Fin m → Prop) : Fin m :=
  if h : ∃ i, p i then Classical.choose h else i₀

omit [Fintype V] [Fintype U] [DecidableEq U] in
def label (P : KGraph k (Fin m)) (i₀ : Fin m) (G : KGraph k V)
    (a : Fin m → V) (v : V) : Fin m :=
  labelOf i₀ (Compatible P G a v)

omit [Fintype V] [Fintype U] [DecidableEq U] in
theorem label_eq_of_unique (P : KGraph k (Fin m)) (i₀ : Fin m)
    (G : KGraph k V) (a : Fin m → V) (v : V) (i : Fin m)
    (hi : Compatible P G a v i)
    (huniq : ∀ j, Compatible P G a v j → j = i) :
    label P i₀ G a v = i := by
  unfold label labelOf
  rw [dite_eq_left (show ∃ i, Compatible P G a v i from ⟨i, hi⟩)]
  exact huniq _ (Classical.choose_spec _)

omit [Fintype V] in
theorem witness_clone (P : KGraph k (Fin m)) (G : KGraph k V)
    (f : U → V) (a : Fin m → U) :
    Witness P (G.clone f) a ↔ Witness P G (f ∘ a) := by
  unfold Witness
  apply forall_congr'
  intro e
  apply imp_congr_right
  intro he
  rw [mem_clone_iff_image_of_card_le G f _
    (by simpa only [P.uniform e he] using (Finset.card_image_le (s := e) (f := a)))]
  rw [Finset.image_image]

omit [Fintype V] [Fintype U] [DecidableEq U] in
theorem card_linkInsert_le (P : KGraph k (Fin m))
    {e : Finset (Fin m)} (he : e ∈ P.edges) {i : Fin m} (hi : i ∈ e)
    (a : Fin m → V) (v : V) :
    (insert v ((e.erase i).image a)).card ≤ k := by
  have hc := Finset.card_insert_le v ((e.erase i).image a)
  have hm := Finset.card_image_le (s := e.erase i) (f := a)
  have hec := Finset.card_erase_add_one hi
  have hk := P.uniform e he
  omega

omit [Fintype V] in
theorem compatible_clone (P : KGraph k (Fin m)) (G : KGraph k V)
    (f : U → V) (a : Fin m → U) (v : U) (i : Fin m) :
    Compatible P (G.clone f) a v i ↔ Compatible P G (f ∘ a) (f v) i := by
  unfold Compatible
  apply forall_congr'
  intro e
  apply imp_congr_right
  intro he
  apply imp_congr_right
  intro hi
  rw [mem_clone_iff_image_of_card_le G f _ (card_linkInsert_le P he hi a v)]
  rw [Finset.image_insert, Finset.image_image]

omit [Fintype V] in
theorem label_clone (P : KGraph k (Fin m)) (i₀ : Fin m) (G : KGraph k V)
    (f : U → V) (a : Fin m → U) (v : U) :
    label P i₀ (G.clone f) a v = label P i₀ G (f ∘ a) (f v) := by
  apply congrArg (labelOf i₀)
  funext i
  exact propext (compatible_clone P G f a v i)

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
theorem exists_edge_pair (P : KGraph k (Fin m))
    (hP : PairCoveredOn P.toPalette Finset.univ)
    {i j : Fin m} (hij : i ≠ j) :
    ∃ e ∈ P.edges, i ∈ e ∧ j ∈ e := by
  obtain ⟨t, ht, _, ⟨a, ha⟩, b, hb⟩ :=
    hP i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  exact ⟨tupleEdge t, mem_toPalette.mp ht,
    ha ▸ mem_tupleEdge_self t a, hb ▸ mem_tupleEdge_self t b⟩

omit [Fintype V] [Fintype U] [DecidableEq U] in
theorem hom_injective (P : KGraph k (Fin m))
    (hP : PairCoveredOn P.toPalette Finset.univ) {G : KGraph k V}
    (f : KGraph.Hom P G) : Function.Injective f := by
  intro i j he
  by_contra hij
  obtain ⟨e, heP, hi, hj⟩ := exists_edge_pair P hP hij
  exact hij (f.injective_on_edge heP hi hj he)

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
theorem selfHom_edge_iff (P : KGraph k (Fin m))
    (hP : PairCoveredOn P.toPalette Finset.univ) (f : KGraph.Hom P P)
    (s : Finset (Fin m)) : s.image f ∈ P.edges ↔ s ∈ P.edges := by
  have hf := hom_injective P hP f
  have himage : P.edges.image (fun e => e.image f) = P.edges := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      exact f.map_edge e' he'
    · rw [Finset.card_image_of_injective _ (Finset.image_injective hf)]
  constructor
  · intro hs
    rw [← himage] at hs
    obtain ⟨e, he, hes⟩ := Finset.mem_image.mp hs
    exact (Finset.image_injective hf hes) ▸ he
  · exact f.map_edge s

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
theorem compatible_selfHom_iff (P : KGraph k (Fin m))
    (hP : PairCoveredOn P.toPalette Finset.univ) (f : KGraph.Hom P P)
    (i j : Fin m) : Compatible P P f (f i) j ↔ j = i := by
  constructor
  · intro hc
    by_contra hji
    obtain ⟨e, he, hj, hi⟩ := exists_edge_pair P hP hji
    have hem := hc e he hj
    have hi' : f i ∈ (e.erase j).image f :=
      Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨Ne.symm hji, hi⟩, rfl⟩
    rw [Finset.insert_eq_of_mem hi'] at hem
    have hm := Finset.card_image_le (s := e.erase j) (f := f)
    have hec := Finset.card_erase_add_one hj
    have hc₁ := P.uniform _ hem
    have hc₂ := P.uniform _ he
    omega
  · rintro rfl e he hi
    rw [← Finset.image_insert, Finset.insert_erase hi]
    exact f.map_edge e he

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
theorem label_selfHom (P : KGraph k (Fin m)) (i₀ : Fin m)
    (hP : PairCoveredOn P.toPalette Finset.univ) (f : KGraph.Hom P P)
    (i : Fin m) : label P i₀ P f (f i) = i :=
  label_eq_of_unique P i₀ P f (f i) i
    ((compatible_selfHom_iff P hP f i i).mpr rfl)
    (fun j hj => (compatible_selfHom_iff P hP f i j).mp hj)

omit [Fintype U] [DecidableEq U] in
theorem recoveredLabel_comp (P : KGraph k (Fin m)) (i₀ : Fin m)
    (hP : PairCoveredOn P.toPalette Finset.univ) (l : V → Fin m)
    (a : Fin m → V) (ha : Witness P (P.clone l) a) (v : V) :
    l (a (label P i₀ (P.clone l) a v)) = l v := by
  let f := witnessHom P P (l ∘ a) ((witness_clone P P l a).mp ha)
  obtain ⟨i, hi⟩ := (Finite.surjective_of_injective (hom_injective P hP f)) (l v)
  rw [label_clone]
  change f (label P i₀ P f (l v)) = l v
  rw [← hi, label_selfHom P i₀ hP f i]

omit [Fintype U] [DecidableEq U] in
/-- Every genuine template clone is reconstructed exactly on an actual anchor. -/
theorem clone_eq_recovered (P : KGraph k (Fin m)) (i₀ : Fin m)
    (hP : PairCoveredOn P.toPalette Finset.univ) (l : V → Fin m)
    (a : Fin m → V) (ha : Witness P (P.clone l) a) :
    P.clone l = P.clone (label P i₀ (P.clone l) a) := by
  let f := witnessHom P P (l ∘ a) ((witness_clone P P l a).mp ha)
  have hcomp : f ∘ label P i₀ (P.clone l) a = l :=
    funext (recoveredLabel_comp P i₀ hP l a ha)
  apply KGraph.ext
  ext s
  have himage : s.image l = (s.image (label P i₀ (P.clone l) a)).image f := by
    rw [Finset.image_image]
    exact congrArg (fun b => s.image b) hcomp.symm
  rw [KGraph.mem_clone, KGraph.mem_clone, himage, selfHom_edge_iff P hP f]

end SingletonTransfer.Structure.PairCoveredTemplate
