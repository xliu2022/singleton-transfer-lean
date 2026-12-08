module

public import SingletonTransfer.Structure.BoundedColorabilitySupport
public import SingletonTransfer.Structure.HomProfiles

/-!
# A finite forbidden family for a finite list of templates

The family contains the actual small three-graphs having no homomorphism to
any listed template.  The size bound also allows the ordered-pair attachments
used to identify extremal kernels.  No extremal classification is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.MultiColorability

open KGraph Palette

attribute [local instance] Classical.propDecidable

universe u v
variable {ι : Type u} {m : ℕ}

def bound (m : ℕ) : ℕ := BoundedColorability.bound m + (m + 3)^2

abbrev Candidate (m : ℕ) := Σ n : Fin (bound m + 1), KGraph 3 (Fin n.val)

def Index (T : ι → KGraph 3 (Fin m)) :=
  {Q : Candidate m // ¬ ∃ i, Nonempty (KGraph.Hom Q.2 (T i))}

instance (T : ι → KGraph 3 (Fin m)) : Fintype (Index T) := by
  unfold Index
  infer_instance

instance (T : ι → KGraph 3 (Fin m)) : DecidableEq (Index T) := Classical.decEq _

def order {T : ι → KGraph 3 (Fin m)} (i : Index T) : ℕ := i.val.1.val

abbrev Vertex {T : ι → KGraph 3 (Fin m)} (i : Index T) := Fin (order i)

def family (T : ι → KGraph 3 (Fin m)) (i : Index T) : KGraph 3 (Vertex i) := i.val.2

def tests (T : ι → KGraph 3 (Fin m)) (i : Index T) : FiniteGraph 3 :=
  ⟨order i, family T i⟩

theorem order_le_bound {T : ι → KGraph 3 (Fin m)} (i : Index T) :
    order i ≤ bound m := Nat.le_of_lt_succ i.val.1.isLt

def indexOf (T : ι → KGraph 3 (Fin m)) {n : ℕ} (G : KGraph 3 (Fin n))
    (hn : n ≤ bound m) (hG : ¬ ∃ i, Nonempty (KGraph.Hom G (T i))) : Index T :=
  ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, G⟩, hG⟩

theorem family_edges_nonempty [Nonempty ι] (T : ι → KGraph 3 (Fin m))
    (hm : 0 < m) (i : Index T) : (family T i).edges.Nonempty := by
  by_contra hn
  have hempty : (family T i).edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  apply i.property
  refine ⟨Classical.arbitrary ι, ⟨⟨fun _ => ⟨0, hm⟩, ?_⟩⟩⟩
  intro e he
  exact (Finset.notMem_empty e (hempty ▸ he)).elim

theorem homFree_of_hom_to_template (T : ι → KGraph 3 (Fin m)) (i : ι)
    {V : Type v} [DecidableEq V] {G : KGraph 3 V} (f : KGraph.Hom G (T i)) :
    HomFreeFamily (family T) G := by
  rintro j ⟨g⟩
  exact j.property ⟨i, ⟨f.comp g⟩⟩

theorem template_homFree (T : ι → KGraph 3 (Fin m)) (i : ι) :
    HomFreeFamily (family T) (T i) :=
  homFree_of_hom_to_template T i (KGraph.Hom.refl (T i))

theorem clone_homFree (T : ι → KGraph 3 (Fin m)) (i : ι)
    {V : Type v} [Fintype V] [DecidableEq V] (f : V → Fin m) :
    HomFreeFamily (family T) ((T i).clone f) :=
  homFree_of_hom_to_template T i ((T i).cloneProjection f)

/-- Every avoided small graph has an actual coloring by one listed template. -/
theorem exists_hom_of_small (T : ι → KGraph 3 (Fin m))
    {V : Type v} [Fintype V] [DecidableEq V] (G : KGraph 3 V)
    (hn : Fintype.card V ≤ bound m) (hG : HomFreeFamily (family T) G) :
    ∃ i, Nonempty (KGraph.Hom G (T i)) := by
  let e := Fintype.equivFin V
  let Q := G.relabel e
  by_contra hnot
  have hQ : ¬ ∃ i, Nonempty (KGraph.Hom Q (T i)) := by
    rintro ⟨i, ⟨f⟩⟩
    exact hnot ⟨i, ⟨f.comp (G.relabelEmbedding e).toHom⟩⟩
  let j := indexOf T Q hn hQ
  exact hG j ⟨(G.relabelInverseEmbedding e).toHom⟩

theorem nonemptyIndex (T : ι → KGraph 3 (Fin m)) (hm : 3 ≤ m) :
    Nonempty (Index T) := by
  have hnot : ¬ ∃ i, Nonempty (KGraph.Hom (BoundedColorability.completeThree (m+1))
      (T i)) := by
    rintro ⟨i, ⟨f⟩⟩
    have hcard := Fintype.card_le_of_injective f
      (BoundedColorability.completeThree_hom_injective (T i) (by omega) f)
    simp only [Fintype.card_fin] at hcard
    omega
  exact ⟨indexOf T (BoundedColorability.completeThree (m+1))
    (by unfold bound BoundedColorability.bound; omega) hnot⟩

end SingletonTransfer.Structure.MultiColorability
