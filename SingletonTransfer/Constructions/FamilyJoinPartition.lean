module

public import SingletonTransfer.Density.Ordinary

/-!
# The actual finite-family join class in arbitrary uniformity

The data part is forbidden-family free in the injective sense.  Independent
parts and isolated vertices are retained exactly by pullback along embeddings.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w z

variable {k : ℕ} {ι : Type u} {C : ι → Type v}
  {V : Type w} {W : Type z}

/-- An independent vertex set contains no complete edge. -/
def Independent (G : KGraph k V) (Z : Finset V) : Prop :=
  ∀ e ∈ G.edges, ¬ e ⊆ Z

/-- `none` is the data part; every named part is independent. -/
structure JoinPartition [DecidableEq V]
    (F : ∀ i, KGraph k (C i)) (G : KGraph k V) (A : Type*) where
  color : V → Option A
  independent : ∀ a (e : Finset V), e ∈ G.edges → ¬ ∀ v ∈ e, color v = some a
  data_free : ∀ i (f : Embedding (F i) G), ∃ v, color (f v) ≠ none

/-- The join class is hereditary under ordinary injective embeddings. -/
def JoinPartition.comap [DecidableEq V] [DecidableEq W]
    {F : ∀ i, KGraph k (C i)} {G : KGraph k V} {H : KGraph k W} {A : Type*}
    (P : JoinPartition F G A) (f : Embedding H G) : JoinPartition F H A where
  color := P.color ∘ f
  independent := by
    intro a e he hcolor
    apply P.independent a (e.image f) (f.map_edge e he)
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact hcolor w hw
  data_free i g := P.data_free i (f.comp g)

variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem Independent.induce_eq_empty {G : KGraph k V} {Z : Finset V}
    (hZ : G.Independent Z) : G.induce Z = empty k Z := by
  apply KGraph.ext
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hedge := (mem_edges_induce G Z e).mp he
  apply hZ (e.image Subtype.val) hedge
  intro v hv
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
  exact w.property

theorem JoinPartition.independent_fiber {F : ∀ i, KGraph k (C i)}
    {G : KGraph k V} {A : Type*} [DecidableEq A]
    (P : JoinPartition F G A) (a : A) :
    G.Independent (Finset.univ.filter fun v => P.color v = some a) := by
  intro e he hsub
  apply P.independent a e he
  intro v hv
  exact (Finset.mem_filter.mp (hsub hv)).2

theorem JoinPartition.data_fiber_free {F : ∀ i, KGraph k (C i)}
    {G : KGraph k V} {A : Type*} [DecidableEq A]
    (P : JoinPartition F G A) :
    FreeFamily F (G.induce (Finset.univ.filter fun v => P.color v = none)) := by
  intro i h
  obtain ⟨g⟩ := h
  obtain ⟨v, hv⟩ := P.data_free i ((G.induceEmbedding _).comp g)
  exact hv (Finset.mem_filter.mp (g v).property).2

omit [Fintype V] in
/-- A graph outside the join class is forbidden in every member of that class. -/
theorem JoinPartition.free_of_outside [DecidableEq W]
    {F : ∀ i, KGraph k (C i)} {G : KGraph k V} {H : KGraph k W} {A : Type*}
    (P : JoinPartition F G A) (hout : ¬ Nonempty (JoinPartition F H A)) : G.Free H := by
  rintro ⟨f⟩
  exact hout ⟨P.comap f⟩

end SingletonTransfer.KGraph
