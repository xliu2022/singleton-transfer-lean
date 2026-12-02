module

public import SingletonTransfer.Constructions.FamilyJoinPartition
public import Mathlib.Data.Fintype.Sum

/-!
# The actual join in arbitrary uniformity

There is one data part carrying the original graph and `q` independent parts
of order `t`.  Every injective tuple meeting two parts is an edge.
-/

@[expose] public section

namespace SingletonTransfer.CoordinateJoin

universe u v w

abbrev Vertex (V : Type u) (q t : ℕ) := V ⊕ (Fin q × Fin t)

def color {V : Type u} {q t : ℕ} : Vertex V q t → Option (Fin q)
  | .inl _ => none
  | .inr p => some p.1

variable {k q t : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def dataTuples (G : KGraph k V) (q t : ℕ) : Finset (Fin k → Vertex V q t) :=
  G.toPalette.tuples.image (fun x => Sum.inl ∘ x)

def Mixed (x : Fin k → Vertex V q t) : Prop :=
  ∃ i j, color (x i) ≠ color (x j)

instance (x : Fin k → Vertex V q t) : Decidable (Mixed x) := by
  unfold Mixed
  infer_instance

def palette (G : KGraph k V) (q t : ℕ) : Palette k (Vertex V q t) where
  tuples := Finset.univ.filter fun x => Function.Injective x ∧
    (x ∈ dataTuples G q t ∨ Mixed x)

@[simp] theorem mem_palette (G : KGraph k V) (x : Fin k → Vertex V q t) :
    x ∈ (palette G q t).tuples ↔
      Function.Injective x ∧ (x ∈ dataTuples G q t ∨ Mixed x) := by
  simp [palette]

theorem palette_rainbow (G : KGraph k V) (q t : ℕ) : (palette G q t).Rainbow :=
  fun x hx => (mem_palette G x).mp hx |>.1

theorem palette_symmetric (G : KGraph k V) (q t : ℕ) : (palette G q t).Symmetric := by
  intro σ x hx
  obtain ⟨hinj, hdata | hmix⟩ := (mem_palette G x).mp hx
  · apply (mem_palette G _).mpr
    refine ⟨hinj.comp σ.injective, Or.inl ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdata
    exact Finset.mem_image.mpr ⟨y ∘ σ, G.toPalette_symmetric σ y hy, rfl⟩
  · apply (mem_palette G _).mpr
    refine ⟨hinj.comp σ.injective, Or.inr ?_⟩
    obtain ⟨i, j, hij⟩ := hmix
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

def graph (G : KGraph k V) (q t : ℕ) : KGraph k (Vertex V q t) :=
  (palette G q t).toKGraph (palette_rainbow G q t)

@[simp] theorem toPalette_graph (G : KGraph k V) (q t : ℕ) :
    (graph G q t).toPalette = palette G q t :=
  Palette.toKGraph_toPalette (palette_rainbow G q t) (palette_symmetric G q t)

omit [DecidableEq V] in
@[simp] theorem vertex_card (q t : ℕ) :
    Fintype.card (Vertex V q t) = Fintype.card V + q * t := by simp [Vertex]

@[simp] theorem mem_dataTuples (G : KGraph k V) (x : Fin k → V) :
    (Sum.inl ∘ x : Fin k → Vertex V q t) ∈ dataTuples G q t ↔
      x ∈ G.toPalette.tuples := by
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
    have hyx : y = x := funext fun i => Sum.inl_injective (congrFun he i)
    exact hyx ▸ hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

omit [Fintype V] [DecidableEq V] in
@[simp] theorem not_mixed_data (x : Fin k → V) :
    ¬ Mixed (Sum.inl ∘ x : Fin k → Vertex V q t) := by
  rintro ⟨i, j, hij⟩
  exact hij rfl

@[simp] theorem mem_graph_data_tuple (G : KGraph k V) (x : Fin k → V) :
    (Sum.inl ∘ x : Fin k → Vertex V q t) ∈ (graph G q t).toPalette.tuples ↔
      x ∈ G.toPalette.tuples := by
  rw [toPalette_graph, mem_palette, mem_dataTuples]
  simp only [not_mixed_data, or_false]
  exact ⟨And.right, fun hx => ⟨Sum.inl_injective.comp (G.toPalette_rainbow x hx), hx⟩⟩

theorem mem_graph_data_edge (G : KGraph k V) (e : Finset V) :
    e.image Sum.inl ∈ (graph G q t).edges ↔ e ∈ G.edges := by
  constructor
  · intro he
    have hecard : e.card = k := by
      simpa only [Finset.card_image_of_injective _ Sum.inl_injective] using
        (graph G q t).uniform _ he
    have ht : (Sum.inl ∘ KGraph.enumerate e hecard : Fin k → Vertex V q t) ∈
        (graph G q t).toPalette.tuples := by
      rw [KGraph.mem_toPalette, KGraph.tupleEdge_comp, KGraph.tupleEdge_enumerate]
      exact he
    have ht' := (mem_graph_data_tuple G _).mp ht
    simpa only [KGraph.mem_toPalette, KGraph.tupleEdge_enumerate] using ht'
  · intro he
    have ht : KGraph.enumerate e (G.uniform e he) ∈ G.toPalette.tuples := by
      simpa only [KGraph.mem_toPalette, KGraph.tupleEdge_enumerate] using he
    have ht' := (mem_graph_data_tuple (q := q) (t := t) G _).mpr ht
    simpa only [KGraph.mem_toPalette, KGraph.tupleEdge_comp, KGraph.tupleEdge_enumerate]
      using ht'

def dataEmbedding (G : KGraph k V) (q t : ℕ) : KGraph.Embedding G (graph G q t) where
  toFun := Sum.inl
  injective := Sum.inl_injective
  map_edge := fun e he => (mem_graph_data_edge G e).mpr he

/-- Every original forbidden-free host gives an actual member of the join
class, uniformly in the whole forbidden family. -/
noncomputable def partition {ι : Type v} {C : ι → Type w}
    (F : ∀ i, KGraph k (C i)) (G : KGraph k V) (q t : ℕ)
    (hk : 0 < k) (hfree : KGraph.FreeFamily F G) :
    KGraph.JoinPartition F (graph G q t) (Fin q) where
  color := color
  independent := by
    intro a e he hcolor
    obtain ⟨x, hx, rfl⟩ := (KGraph.mem_edges_iff (graph G q t) e).mp he
    rw [toPalette_graph, mem_palette] at hx
    rcases hx.2 with hdata | hmixed
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hdata
      have h := hcolor _ (KGraph.mem_tupleEdge_self (Sum.inl ∘ y) ⟨0, hk⟩)
      simp [color] at h
    · obtain ⟨i, j, hij⟩ := hmixed
      exact hij ((hcolor _ (KGraph.mem_tupleEdge_self x i)).trans
        (hcolor _ (KGraph.mem_tupleEdge_self x j)).symm)
  data_free := by
    intro i f
    by_contra hn
    push Not at hn
    have hex (v : C i) : ∃ x : V, f v = Sum.inl x := by
      cases hv : f v with
      | inl x => exact ⟨x, rfl⟩
      | inr p => have h := hn v; simp [hv, color] at h
    choose g hg using hex
    apply hfree i
    exact ⟨{
      toFun := g
      injective := by
        intro x y hxy
        apply f.injective
        rw [hg x, hg y, hxy]
      map_edge := by
        intro e he
        apply (mem_graph_data_edge G (e.image g)).mp
        have h := f.map_edge e he
        have heq : (e.image g).image Sum.inl = e.image f := by
          rw [Finset.image_image]
          apply Finset.image_congr
          intro x _
          exact (hg x).symm
        rw [heq]
        exact h
    }⟩

end SingletonTransfer.CoordinateJoin
