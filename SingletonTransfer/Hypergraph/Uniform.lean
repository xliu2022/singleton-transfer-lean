module

public import SingletonTransfer.Palette.Basic
public import SingletonTransfer.Hypergraph.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Basic

/-!
# Uniform hypergraphs as symmetric rainbow palettes

Vertices are explicit, including isolated vertices. A hypergraph homomorphism
maps each edge onto an edge; vertices outside a common edge may be identified.
The associated palette consists of all orderings of the unordered edges.
-/

@[expose] public section

namespace SingletonTransfer

universe u v w

structure KGraph (k : ℕ) (V : Type u) where
  edges : Finset (Finset V)
  uniform : ∀ e ∈ edges, e.card = k

namespace KGraph

variable {k : ℕ} {V : Type u} {W : Type v} {U : Type w}

@[ext] theorem ext {G H : KGraph k V} (h : G.edges = H.edges) : G = H := by
  cases G
  cases H
  simpa using h

section TupleEdge
variable [DecidableEq V]

/-- Forget the ordering of a tuple. Repetitions, if present, disappear. -/
def tupleEdge (t : Fin k → V) : Finset V := Finset.univ.image t

@[simp] theorem mem_tupleEdge {t : Fin k → V} {v : V} :
    v ∈ tupleEdge t ↔ ∃ i, t i = v := by
  simp [tupleEdge]

theorem mem_tupleEdge_self (t : Fin k → V) (i : Fin k) : t i ∈ tupleEdge t :=
  mem_tupleEdge.mpr ⟨i, rfl⟩

theorem tupleEdge_card (t : Fin k → V) (ht : Function.Injective t) :
    (tupleEdge t).card = k := by
  simp [tupleEdge, Finset.card_image_of_injective _ ht]

theorem injective_of_tupleEdge_card {t : Fin k → V} (ht : (tupleEdge t).card = k) :
    Function.Injective t := by
  have hcard : (Finset.univ.image t).card = (Finset.univ : Finset (Fin k)).card := by
    simpa only [tupleEdge, Finset.card_univ, Fintype.card_fin] using ht
  have h := Finset.card_image_iff.mp hcard
  intro i j hij
  exact h (Finset.mem_univ i) (Finset.mem_univ j) hij

@[simp] theorem tupleEdge_comp_perm (t : Fin k → V) (σ : Equiv.Perm (Fin k)) :
    tupleEdge (t ∘ σ) = tupleEdge t := by
  ext v
  simp only [mem_tupleEdge, Function.comp_apply]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨σ i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨σ.symm i, by simpa using hi⟩

@[simp] theorem tupleEdge_comp [DecidableEq W] (f : V → W) (t : Fin k → V) :
    tupleEdge (f ∘ t) = (tupleEdge t).image f := by
  simp [tupleEdge, Finset.image_image]

/-- Every bijection from positions to an edge enumerates that edge exactly. -/
theorem tupleEdge_equiv (e : Finset V) (σ : Fin k ≃ e) :
    tupleEdge (fun i => (σ i).val) = e := by
  ext v
  rw [mem_tupleEdge]
  constructor
  · rintro ⟨i, rfl⟩
    exact (σ i).property
  · intro hv
    exact ⟨σ.symm ⟨v, hv⟩, by simp⟩

/-- Choose one ordering of a finite edge of the prescribed size. -/
noncomputable def enumerate (e : Finset V) (he : e.card = k) : Fin k → V :=
  fun i => ((Finset.equivFinOfCardEq he).symm i).val

@[simp] theorem tupleEdge_enumerate (e : Finset V) (he : e.card = k) :
    tupleEdge (enumerate e he) = e :=
  tupleEdge_equiv e (Finset.equivFinOfCardEq he).symm

/-- The orderings of a k-element edge are precisely its bijective enumerations. -/
noncomputable def enumerationEquiv (e : Finset V) (he : e.card = k) :
    {t : Fin k → V // tupleEdge t = e} ≃ (Fin k ≃ e) where
  toFun t := Equiv.ofBijective
    (fun i => (⟨t.val i, Eq.mp (congrArg (fun s : Finset V => t.val i ∈ s) t.property)
      (mem_tupleEdge_self t.val i)⟩ : e))
    (by
      constructor
      · intro i j hij
        apply injective_of_tupleEdge_card ((congrArg Finset.card t.property).trans he)
        exact congrArg Subtype.val hij
      · intro v
        have hv : v.val ∈ tupleEdge t.val := by rw [t.property]; exact v.property
        obtain ⟨i, hi⟩ := mem_tupleEdge.mp hv
        exact ⟨i, Subtype.ext hi⟩)
  invFun σ := ⟨fun i => (σ i).val, tupleEdge_equiv e σ⟩
  left_inv t := by
    apply Subtype.ext
    rfl
  right_inv σ := by
    apply Equiv.ext
    intro i
    rfl

/-- Orderings of the same edge differ only by a coordinate permutation. -/
theorem exists_perm_of_tupleEdge_eq {s t : Fin k → V} (hs : Function.Injective s)
    (hst : tupleEdge s = tupleEdge t) : ∃ σ : Equiv.Perm (Fin k), s ∘ σ = t := by
  let es : Fin k ≃ tupleEdge s := enumerationEquiv _ (tupleEdge_card s hs) ⟨s, rfl⟩
  let et : Fin k ≃ tupleEdge s := enumerationEquiv _ (tupleEdge_card s hs) ⟨t, hst.symm⟩
  refine ⟨et.trans es.symm, ?_⟩
  funext i
  exact congrArg Subtype.val (es.apply_symm_apply (et i))

end TupleEdge

section Maps
variable [DecidableEq V] [DecidableEq W] [DecidableEq U]

/-- Edge-preserving maps may identify vertices only when no edge is collapsed. -/
structure Hom (G : KGraph k V) (H : KGraph k W) where
  toFun : V → W
  map_edge : ∀ e ∈ G.edges, e.image toFun ∈ H.edges

instance {G : KGraph k V} {H : KGraph k W} :
    CoeFun (Hom G H) (fun _ => V → W) := ⟨Hom.toFun⟩

namespace Hom

def refl (G : KGraph k V) : Hom G G where
  toFun := id
  map_edge := fun e he => by simpa using he

def comp {G : KGraph k V} {H : KGraph k W} {K : KGraph k U}
    (g : Hom H K) (f : Hom G H) : Hom G K where
  toFun := g ∘ f
  map_edge := fun e he => by
    simpa only [Finset.image_image] using g.map_edge _ (f.map_edge e he)

@[simp] theorem refl_apply (G : KGraph k V) (v : V) : refl G v = v := rfl

omit [DecidableEq V] in
@[simp] theorem comp_apply {G : KGraph k V} {H : KGraph k W} {K : KGraph k U}
    (g : Hom H K) (f : Hom G H) (v : V) : g.comp f v = g (f v) := rfl

omit [DecidableEq V] in
/-- Uniformity forces a homomorphism to be injective on each source edge. -/
theorem injective_on_edge {G : KGraph k V} {H : KGraph k W}
    (f : Hom G H) {e : Finset V} (he : e ∈ G.edges) : Set.InjOn f e := by
  apply Finset.card_image_iff.mp
  exact (H.uniform _ (f.map_edge e he)).trans (G.uniform e he).symm

end Hom

/-- An embedding preserves edges and is injective on all vertices. -/
structure Embedding (G : KGraph k V) (H : KGraph k W) extends Hom G H where
  injective : Function.Injective toFun

instance {G : KGraph k V} {H : KGraph k W} :
    CoeFun (Embedding G H) (fun _ => V → W) := ⟨fun f => f.toFun⟩

namespace Embedding

def refl (G : KGraph k V) : Embedding G G where
  toHom := Hom.refl G
  injective := Function.injective_id

def comp {G : KGraph k V} {H : KGraph k W} {K : KGraph k U}
    (g : Embedding H K) (f : Embedding G H) : Embedding G K where
  toHom := g.toHom.comp f.toHom
  injective := g.injective.comp f.injective

end Embedding
end Maps

section Palette
variable [Fintype V] [DecidableEq V]

/-- The associated palette contains every ordering of every edge. -/
def toPalette (G : KGraph k V) : Palette k V where
  tuples := Finset.univ.filter (fun t => tupleEdge t ∈ G.edges)

@[simp] theorem mem_toPalette {G : KGraph k V} {t : Fin k → V} :
    t ∈ G.toPalette.tuples ↔ tupleEdge t ∈ G.edges := by
  simp [toPalette]

theorem toPalette_rainbow (G : KGraph k V) : G.toPalette.Rainbow := by
  intro t ht
  exact injective_of_tupleEdge_card (G.uniform _ (mem_toPalette.mp ht))

theorem toPalette_symmetric (G : KGraph k V) : G.toPalette.Symmetric := by
  intro σ t ht
  rw [mem_toPalette, tupleEdge_comp_perm]
  exact mem_toPalette.mp ht

theorem mem_edges_iff (G : KGraph k V) (e : Finset V) :
    e ∈ G.edges ↔ ∃ t ∈ G.toPalette.tuples, tupleEdge t = e := by
  constructor
  · intro he
    exact ⟨enumerate e (G.uniform e he), by simpa using he, tupleEdge_enumerate _ _⟩
  · rintro ⟨t, ht, rfl⟩
    exact mem_toPalette.mp ht

/-- A graph homomorphism is exactly a palette homomorphism on the same vertices. -/
def Hom.toPalette [Fintype W] [DecidableEq W] {G : KGraph k V} {H : KGraph k W}
    (f : Hom G H) : Palette.Hom G.toPalette H.toPalette where
  toFun := f
  map_tuple := fun t ht => by
    rw [mem_toPalette, tupleEdge_comp]
    exact f.map_edge _ (mem_toPalette.mp ht)

def Hom.ofPalette [Fintype W] [DecidableEq W] {G : KGraph k V} {H : KGraph k W}
    (f : Palette.Hom G.toPalette H.toPalette) : Hom G H where
  toFun := f
  map_edge := fun e he => by
    obtain ⟨t, ht, rfl⟩ := (mem_edges_iff G e).mp he
    simpa using f.map_tuple t ht

theorem hom_toPalette_iff [Fintype W] [DecidableEq W] (G : KGraph k V) (H : KGraph k W) :
    Nonempty (Palette.Hom G.toPalette H.toPalette) ↔ Nonempty (Hom G H) :=
  ⟨fun ⟨f⟩ => ⟨Hom.ofPalette f⟩, fun ⟨f⟩ => ⟨f.toPalette⟩⟩

/-- Distinct unordered edges have disjoint sets of orderings. -/
noncomputable def tupleEquiv (G : KGraph k V) :
    G.toPalette.tuples ≃ Σ e : G.edges, (Fin k ≃ (e.val : Finset V)) :=
  (Equiv.sigmaSubtypeFiberEquivSubtype tupleEdge (fun _ => mem_toPalette)).symm.trans
    (Equiv.sigmaCongrRight (fun e => enumerationEquiv e.val (G.uniform _ e.property)))

theorem card_toPalette (G : KGraph k V) :
    G.toPalette.tuples.card = k.factorial * G.edges.card := by
  classical
  calc
    G.toPalette.tuples.card = Fintype.card (Σ e : G.edges, (Fin k ≃ (e.val : Finset V))) :=
      (Fintype.card_coe _).symm.trans (Fintype.card_congr G.tupleEquiv)
    _ = ∑ e : G.edges, k.factorial := by
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro e _
      simpa using Fintype.card_equiv (Finset.equivFinOfCardEq (G.uniform _ e.property)).symm
    _ = k.factorial * G.edges.card := by simp [Nat.mul_comm]

end Palette

end KGraph

namespace Palette

variable {k : ℕ} {V : Type u} [DecidableEq V]

/-- Forget the ordering of the tuples of a rainbow palette. -/
def toKGraph (P : Palette k V) (hP : P.Rainbow) : KGraph k V where
  edges := P.tuples.image KGraph.tupleEdge
  uniform := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    exact KGraph.tupleEdge_card t (hP t ht)

@[simp] theorem mem_toKGraph {P : Palette k V} {hP : P.Rainbow} {e : Finset V} :
    e ∈ (P.toKGraph hP).edges ↔ ∃ t ∈ P.tuples, KGraph.tupleEdge t = e :=
  Finset.mem_image

/-- Symmetry and the rainbow condition identify palettes exactly with simple
uniform hypergraphs, on the original vertex type. -/
theorem toKGraph_toPalette [Fintype V] {P : Palette k V}
    (hR : P.Rainbow) (hS : P.Symmetric) : (P.toKGraph hR).toPalette = P := by
  have he : (P.toKGraph hR).toPalette.tuples = P.tuples := by
    ext t
    rw [KGraph.mem_toPalette, mem_toKGraph]
    constructor
    · rintro ⟨s, hs, hst⟩
      obtain ⟨σ, rfl⟩ := KGraph.exists_perm_of_tupleEdge_eq (hR s hs) hst
      exact hS σ s hs
    · intro ht
      exact ⟨t, ht, rfl⟩
  cases P
  exact congrArg Palette.mk he

end Palette

namespace KGraph

variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

@[simp] theorem toPalette_toKGraph (G : KGraph k V) :
    G.toPalette.toKGraph G.toPalette_rainbow = G := by
  have he : (G.toPalette.toKGraph G.toPalette_rainbow).edges = G.edges := by
    ext e
    rw [Palette.mem_toKGraph, ← mem_edges_iff]
  exact KGraph.ext he

end KGraph

namespace ThreeGraph

variable {V : Type u} [DecidableEq V]

/-- The earlier three-uniform model is the specialization at k = 3. -/
def toKGraph (G : ThreeGraph V) : KGraph 3 V := ⟨G.edges, G.uniform⟩

@[simp] theorem toKGraph_edges (G : ThreeGraph V) : G.toKGraph.edges = G.edges := rfl

end ThreeGraph
end SingletonTransfer
