module

public import SingletonTransfer.Structure.LagrangianCapacity
public import SingletonTransfer.Palette.OptimalSupport
public import SingletonTransfer.Hypergraph.Relabel

/-!
# A finite family forbidding small non-colorable triple systems

For a finite template `T`, the family consists of all labelled triple systems
of order at most `m + 1 + choose (m + 1) 2` with no homomorphism to `T`.
The indices are an actual finite subtype, including all isolated vertices.
Every graph mapping to `T` avoids the whole family by homomorphisms.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.BoundedColorability

open KGraph Palette
open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u

/-- Seven selected vertices and one completion for each pair give 28 vertices. -/
def bound (m : ℕ) : ℕ := m + 1 + (m + 1).choose 2

/-- The complete finite list of labelled candidates up to the stated bound. -/
abbrev Candidate (m : ℕ) := Σ n : Fin (bound m + 1), KGraph 3 (Fin n.val)

/-- Only genuine failures of template colorability enter the forbidden family. -/
def Index {m : ℕ} (T : KGraph 3 (Fin m)) :=
  {Q : Candidate m // ¬ Nonempty (KGraph.Hom Q.2 T)}

instance {m : ℕ} (T : KGraph 3 (Fin m)) : Fintype (Index T) := by
  unfold Index
  infer_instance

instance {m : ℕ} (T : KGraph 3 (Fin m)) : DecidableEq (Index T) :=
  Classical.decEq _

def order {m : ℕ} {T : KGraph 3 (Fin m)} (i : Index T) : ℕ := i.val.1.val

abbrev Vertex {m : ℕ} {T : KGraph 3 (Fin m)} (i : Index T) := Fin (order i)

def family {m : ℕ} (T : KGraph 3 (Fin m)) (i : Index T) : KGraph 3 (Vertex i) :=
  i.val.2

theorem order_le_bound {m : ℕ} {T : KGraph 3 (Fin m)} (i : Index T) :
    order i ≤ bound m := by
  exact Nat.le_of_lt_succ i.val.1.isLt

def indexOf {m n : ℕ} (T : KGraph 3 (Fin m)) (G : KGraph 3 (Fin n))
    (hn : n ≤ bound m) (hG : ¬ Nonempty (KGraph.Hom G T)) : Index T :=
  ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, G⟩, hG⟩

theorem family_edges_nonempty {m : ℕ} (T : KGraph 3 (Fin m))
    (hm : 0 < m) (i : Index T) : (family T i).edges.Nonempty := by
  by_contra hn
  have hempty : (family T i).edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  apply i.property
  refine ⟨⟨fun _ => ⟨0, hm⟩, ?_⟩⟩
  intro e he
  exact (Finset.notMem_empty e (hempty ▸ he)).elim

/-- Every actual homomorphism into the template certifies hom-freeness. -/
theorem homFree_of_hom_to_template {m : ℕ} (T : KGraph 3 (Fin m))
    {V : Type u} [DecidableEq V] {G : KGraph 3 V} (f : KGraph.Hom G T) :
    HomFreeFamily (family T) G := by
  intro i h
  obtain ⟨g⟩ := h
  exact i.property ⟨f.comp g⟩

theorem template_homFree {m : ℕ} (T : KGraph 3 (Fin m)) :
    HomFreeFamily (family T) T :=
  homFree_of_hom_to_template T (KGraph.Hom.refl T)

theorem clone_homFree {m : ℕ} (T : KGraph 3 (Fin m))
    {V : Type u} [Fintype V] [DecidableEq V] (f : V → Fin m) :
    HomFreeFamily (family T) (T.clone f) :=
  homFree_of_hom_to_template T (T.cloneProjection f)

theorem blowup_homFree {m : ℕ} (T : KGraph 3 (Fin m)) (L : ℕ) :
    HomFreeFamily (family T) (T.blowup L) :=
  homFree_of_hom_to_template T (T.blowupProjection L)

/-- An avoided small graph itself has a template coloring, after exact relabeling. -/
theorem nonempty_hom_of_small {m : ℕ} (T : KGraph 3 (Fin m))
    {V : Type u} [Fintype V] [DecidableEq V] (G : KGraph 3 V)
    (hn : Fintype.card V ≤ bound m) (hG : HomFreeFamily (family T) G) :
    Nonempty (KGraph.Hom G T) := by
  let e := Fintype.equivFin V
  let Q := G.relabel e
  by_contra hnot
  have hQ : ¬ Nonempty (KGraph.Hom Q T) := by
    rintro ⟨f⟩
    exact hnot ⟨f.comp (G.relabelEmbedding e).toHom⟩
  let i := indexOf T Q hn hQ
  exact hG i ⟨(G.relabelInverseEmbedding e).toHom⟩

/-- The actual complete triple system supplies a non-colorable small member. -/
def completeThree (n : ℕ) : KGraph 3 (Fin n) where
  edges := Finset.univ.powersetCard 3
  uniform := fun _ he => (Finset.mem_powersetCard.mp he).2

theorem completeThree_hom_injective {m n : ℕ} (T : KGraph 3 (Fin m))
    (hn : 3 ≤ n) (f : KGraph.Hom (completeThree n) T) : Function.Injective f := by
  intro x y hxy
  by_contra hne
  obtain ⟨e, hpair, _, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ ({x, y} : Finset (Fin n)))
    (show ({x, y} : Finset (Fin n)).card ≤ 3 by
      rw [Finset.card_pair hne]
      omega)
    (show 3 ≤ (Finset.univ : Finset (Fin n)).card by simpa using hn)
  have he : e ∈ (completeThree n).edges :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
  exact hne (f.injective_on_edge he (hpair (by simp)) (hpair (by simp)) hxy)

theorem nonemptyIndex {m : ℕ} (T : KGraph 3 (Fin m)) (hm : 3 ≤ m) :
    Nonempty (Index T) := by
  have hnot : ¬ Nonempty (KGraph.Hom (completeThree (m + 1)) T) := by
    rintro ⟨f⟩
    have hcard := Fintype.card_le_of_injective f
      (completeThree_hom_injective T (by omega) f)
    simp only [Fintype.card_fin] at hcard
    omega
  exact ⟨indexOf T (completeThree (m + 1)) (by unfold bound; omega) hnot⟩

end SingletonTransfer.Structure.BoundedColorability
