module

public import SingletonTransfer.Palette.PairGuards
public import SingletonTransfer.Hypergraph.Uniform
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.FinCases

/-!
# One fresh edge for each unordered uncovered pair

The linear order chooses the unique representative `x < y` of an unordered
pair.  Exactly `k - 2` new vertices belong to that pair.  The extension has
the universal property needed to compare this literal manuscript graph
with the older ordered-pair, variable-placement guard construction.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette.CanonicalPairExtension

universe u v

variable {k : ℕ} {V : Type u} [LinearOrder V]

abbrev Pair (P : Palette k V) :=
  {p : V × V // p.1 < p.2 ∧ ¬ PairGuard.Occurs P p.1 p.2}

def placement (hk : 2 ≤ k) : PairGuard.Placement k :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by intro h; have := congrArg Fin.val h; simp at this⟩

abbrev Color (P : Palette k V) (hk : 2 ≤ k) :=
  V ⊕ (Pair P × PairGuard.FreePositions (placement hk))

instance [Fintype V] (P : Palette k V) : Fintype (Pair P) := by
  unfold Pair
  infer_instance

instance [Fintype V] (P : Palette k V) (hk : 2 ≤ k) : Fintype (Color P hk) := by
  unfold Color
  infer_instance

instance (P : Palette k V) (hk : 2 ≤ k) : DecidableEq (Color P hk) := by
  unfold Color
  infer_instance

theorem card_color [Fintype V] (P : Palette k V) (hk : 2 ≤ k) :
    Fintype.card (Color P hk) = Fintype.card V + Fintype.card (Pair P) * (k - 2) := by
  simp [Color, PairGuard.card_freePositions]

def tuple (P : Palette k V) (hk : 2 ≤ k) (p : Pair P) : Fin k → Color P hk := fun i =>
  if hs : i = (placement hk).val.1 then Sum.inl p.val.1
  else if ht : i = (placement hk).val.2 then Sum.inl p.val.2
  else Sum.inr (p, ⟨i, hs, ht⟩)

@[simp] theorem tuple_left (P : Palette k V) (hk : 2 ≤ k) (p : Pair P) :
    tuple P hk p (placement hk).val.1 = Sum.inl p.val.1 := by simp [tuple]

@[simp] theorem tuple_right (P : Palette k V) (hk : 2 ≤ k) (p : Pair P) :
    tuple P hk p (placement hk).val.2 = Sum.inl p.val.2 := by
  simp [tuple, (placement hk).property.symm]

theorem tuple_injective (P : Palette k V) (hk : 2 ≤ k) (p : Pair P) :
    Function.Injective (tuple P hk p) := by
  let pos : Color P hk → Fin k :=
    Sum.elim (fun x => if x = p.val.1 then (placement hk).val.1 else (placement hk).val.2)
      (fun x => x.2.val)
  apply Function.LeftInverse.injective (g := pos)
  intro i
  by_cases hs : i = (placement hk).val.1
  · subst i
    simp [tuple, pos]
  · by_cases ht : i = (placement hk).val.2
    · subst i
      simp [tuple, pos, hs, (ne_of_lt p.property.1).symm]
    · simp [tuple, pos, hs, ht]

section Finite

variable [Fintype V]

def orientedPalette (P : Palette k V) (hk : 2 ≤ k) : Palette k (Color P hk) where
  tuples := (P.image Sum.inl).tuples ∪ Finset.univ.image (tuple P hk)

@[simp] theorem mem_orientedPalette (P : Palette k V) (hk : 2 ≤ k) (t : Fin k → Color P hk) :
    t ∈ (orientedPalette P hk).tuples ↔
      (∃ s ∈ P.tuples, Sum.inl ∘ s = t) ∨ ∃ p, tuple P hk p = t := by
  simp [orientedPalette, mem_image]

/-- Include every ordering of each edge, without duplicating its new vertices. -/
def palette (P : Palette k V) (hk : 2 ≤ k) : Palette k (Color P hk) where
  tuples := Finset.univ.biUnion fun σ : Equiv.Perm (Fin k) =>
    (orientedPalette P hk).tuples.image (fun t => t ∘ σ)

@[simp] theorem mem_palette (P : Palette k V) (hk : 2 ≤ k) (t : Fin k → Color P hk) :
    t ∈ (palette P hk).tuples ↔
      ∃ σ : Equiv.Perm (Fin k), ∃ s ∈ (orientedPalette P hk).tuples, s ∘ σ = t := by
  simp [palette]

theorem oriented_subset (P : Palette k V) (hk : 2 ≤ k) :
    (orientedPalette P hk).tuples ⊆ (palette P hk).tuples := fun t ht =>
  (mem_palette P hk t).mpr ⟨Equiv.refl _, t, ht, rfl⟩

def inclusion (P : Palette k V) (hk : 2 ≤ k) : Hom P (palette P hk) where
  toFun := Sum.inl
  map_tuple := fun t ht => oriented_subset P hk
    ((mem_orientedPalette P hk _).mpr (Or.inl ⟨t, ht, rfl⟩))

theorem symmetric (P : Palette k V) (hk : 2 ≤ k) : (palette P hk).Symmetric := by
  intro τ t ht
  obtain ⟨σ, s, hs, rfl⟩ := (mem_palette P hk t).mp ht
  exact (mem_palette P hk _).mpr ⟨τ.trans σ, s, hs, rfl⟩

theorem rainbow (P : Palette k V) (hk : 2 ≤ k) (hP : P.Rainbow) :
    (palette P hk).Rainbow := by
  intro t ht
  obtain ⟨σ, s, hs, rfl⟩ := (mem_palette P hk t).mp ht
  rcases (mem_orientedPalette P hk s).mp hs with ⟨u, hu, rfl⟩ | ⟨p, rfl⟩
  · exact (Sum.inl_injective.comp (hP u hu)).comp σ.injective
  · exact (tuple_injective P hk p).comp σ.injective

theorem coversPairs (P : Palette k V) (hk : 2 ≤ k) :
    CoversPairs (palette P hk) (inclusion P hk) := by
  intro x y hxy
  by_cases hp : PairGuard.Occurs P x y
  · obtain ⟨t, ht, s, r, hs, hr⟩ := hp
    refine ⟨s, r, fun h => hxy (hs.symm.trans (h ▸ hr)), Sum.inl ∘ t,
      (inclusion P hk).map_tuple t ht, ?_, ?_⟩ <;> simp [hs, hr, inclusion]
  · rcases lt_or_gt_of_ne hxy with hlt | hgt
    · let p : Pair P := ⟨(x,y), hlt, hp⟩
      exact ⟨(placement hk).val.1, (placement hk).val.2, (placement hk).property,
        tuple P hk p, oriented_subset P hk
          ((mem_orientedPalette P hk _).mpr (Or.inr ⟨p, rfl⟩)),
        tuple_left P hk p, tuple_right P hk p⟩
    · have hrev : ¬ PairGuard.Occurs P y x := by
        rintro ⟨t, ht, s, r, hs, hr⟩
        exact hp ⟨t, ht, r, s, hr, hs⟩
      let p : Pair P := ⟨(y,x), hgt, hrev⟩
      exact ⟨(placement hk).val.2, (placement hk).val.1, (placement hk).property.symm,
        tuple P hk p, oriented_subset P hk
          ((mem_orientedPalette P hk _).mpr (Or.inr ⟨p, rfl⟩)),
        tuple_right P hk p, tuple_left P hk p⟩

private theorem exists_placement_perm (hk : 2 ≤ k) (s r : Fin k) (hsr : s ≠ r) :
    ∃ σ : Equiv.Perm (Fin k), σ (placement hk).val.1 = s ∧ σ (placement hk).val.2 = r := by
  let f : Fin 2 → Fin k := ![(placement hk).val.1, (placement hk).val.2]
  let g : Fin 2 → Fin k := ![s,r]
  have hf : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f, (placement hk).property, (placement hk).property.symm]
  have hg : Function.Injective g := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [g]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨σ, hσ 0, hσ 1⟩

/-- A pair-covering map into a symmetric target extends through this single graph. -/
theorem exists_extension_of_coversPairs {W : Type v} {P : Palette k V} (hk : 2 ≤ k)
    {Q : Palette k W} (f : Hom P Q) (hpair : CoversPairs Q f) (hQ : Q.Symmetric) :
    ∃ F : Hom (palette P hk) Q, ∀ x, F (inclusion P hk x) = f x := by
  have hcover (p : Pair P) := hpair p.val.1 p.val.2 (ne_of_lt p.property.1)
  choose s r hsr t ht hs hr using hcover
  choose σ hσs hσr using fun p => exists_placement_perm hk (s p) (r p) (hsr p)
  let F : Color P hk → W := Sum.elim f (fun x => t x.1 (σ x.1 x.2.val))
  have htuple (p : Pair P) : F ∘ tuple P hk p = t p ∘ σ p := by
    funext i
    by_cases hi : i = (placement hk).val.1
    · subst i
      simp only [Function.comp_apply, tuple_left, hσs]
      exact (hs p).symm
    · by_cases hj : i = (placement hk).val.2
      · subst i
        simp only [Function.comp_apply, tuple_right, hσr]
        exact (hr p).symm
      · simp [tuple, F, hi, hj]
  refine ⟨⟨F, ?_⟩, fun _ => rfl⟩
  intro u hu
  obtain ⟨τ, v, hv, rfl⟩ := (mem_palette P hk u).mp hu
  change (F ∘ v) ∘ τ ∈ Q.tuples
  apply hQ τ
  rcases (mem_orientedPalette P hk v).mp hv with ⟨a, ha, rfl⟩ | ⟨p, rfl⟩
  · exact f.map_tuple a ha
  · rw [htuple]
    exact hQ (σ p) _ (ht p)

/-- The literal unordered-pair completion maps to every old guard option. -/
theorem hom_to_ordered_guard (P : Palette k V) (hk : 2 ≤ k) (o : PairGuard.Options P) :
    Nonempty (Hom (palette P hk) (PairGuard.symmetricPalette P o)) := by
  obtain ⟨f, _⟩ := exists_extension_of_coversPairs hk (PairGuard.symmetricInclusion P o)
    (PairGuard.symmetricPalette_coversPairs P o) (PairGuard.symmetricPalette_symmetric P o)
  exact ⟨f⟩

/-- Some old guard option maps back to the literal unordered-pair completion. -/
theorem ordered_guard_hom_to (P : Palette k V) (hk : 2 ≤ k) :
    ∃ o : PairGuard.Options P, Nonempty (Hom (PairGuard.symmetricPalette P o) (palette P hk)) := by
  obtain ⟨o, f, _⟩ := PairGuard.exists_symmetric_extension_of_coversPairs (inclusion P hk)
    (coversPairs P hk) (symmetric P hk)
  exact ⟨o, ⟨f⟩⟩

/-- An injective map of base vertices induces a map of the canonical completions. -/
theorem hom_of_injective_base_hom {W : Type v} [Fintype W] [LinearOrder W]
    {P : Palette k V} {Q : Palette k W} (hk : 2 ≤ k)
    (f : Hom P Q) (hf : Function.Injective f) :
    Nonempty (Hom (palette P hk) (palette Q hk)) := by
  have hp : CoversPairs (palette Q hk) ((inclusion Q hk).comp f) := by
    intro x y hxy
    exact coversPairs Q hk (f x) (f y) (fun h => hxy (hf h))
  obtain ⟨g, _⟩ := exists_extension_of_coversPairs hk ((inclusion Q hk).comp f) hp (symmetric Q hk)
  exact ⟨g⟩

/-- Forgetting tuple order produces exactly one simple edge for each guard. -/
def graph (P : Palette k V) (hk : 2 ≤ k) (hP : P.Rainbow) : KGraph k (Color P hk) :=
  (palette P hk).toKGraph (rainbow P hk hP)

@[simp] theorem graph_toPalette (P : Palette k V) (hk : 2 ≤ k) (hP : P.Rainbow) :
    (graph P hk hP).toPalette = palette P hk := toKGraph_toPalette _ (symmetric P hk)

/-- The edge set is precisely the old edges plus one edge for each unordered missing pair. -/
theorem graph_edges (P : Palette k V) (hk : 2 ≤ k) (hP : P.Rainbow) :
    (graph P hk hP).edges =
      ((P.toKGraph hP).edges.image (fun e => e.image (Sum.inl : V → Color P hk))) ∪
      Finset.univ.image (fun p : Pair P => KGraph.tupleEdge (tuple P hk p)) := by
  ext e
  rw [graph, mem_toKGraph]
  constructor
  · rintro ⟨t, ht, hte⟩
    obtain ⟨σ, u, hu, rfl⟩ := (mem_palette P hk t).mp ht
    rw [KGraph.tupleEdge_comp_perm] at hte
    rcases (mem_orientedPalette P hk u).mp hu with ⟨v, hv, rfl⟩ | ⟨p, rfl⟩
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨KGraph.tupleEdge v, mem_toKGraph.mpr ⟨v, hv, rfl⟩,
        (KGraph.tupleEdge_comp Sum.inl v).symm.trans hte⟩
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hte⟩)
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      obtain ⟨t, ht, rfl⟩ := mem_toKGraph.mp he'
      exact ⟨Sum.inl ∘ t, (inclusion P hk).map_tuple t ht, KGraph.tupleEdge_comp Sum.inl t⟩
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨tuple P hk p, oriented_subset P hk
        ((mem_orientedPalette P hk _).mpr (Or.inr ⟨p, rfl⟩)), rfl⟩

end Finite
end SingletonTransfer.Palette.CanonicalPairExtension
