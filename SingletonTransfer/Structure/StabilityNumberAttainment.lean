module

public import SingletonTransfer.Structure.FiniteRecoveryAndStability
public import SingletonTransfer.Structure.FiniteTestNormalization

/-!
# Transferring attained stability numbers to one finite three-graph

The actual forbidden-graph construction, at its explicit threshold,
preserves the ordinary stability number of every nonempty finite family
of finite three-graphs with nonempty edge sets. Relabeling the constructed
graph gives an actual graph on `Fin n`.

The transfer of an entire spectrum is stated with its original finite-family
attainment theorems as explicit hypotheses. Those literature inputs are not
postulated as axioms or claimed as proved here. The value one is also
realized unconditionally by the actual single-edge three-graph.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

namespace KGraph

universe u v w

variable {k : ℕ} {ι : Type u} {C : ι → Type v} {D : ι → Type w}
  [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (D i)]

/-- Relabeling the forbidden source graphs preserves the actual
near-extremal sequences, including their limiting ordinary density. -/
theorem nearExtremal_relabel_source_iff
    (F : ∀ i, KGraph k (C i)) (e : ∀ i, C i ≃ D i)
    (n : ℕ → ℕ) (G : ∀ j, KGraph k (Fin (n j))) :
    NearExtremal (fun i => (F i).relabel (e i)) n G ↔ NearExtremal F n G := by
  simp only [NearExtremal, Structure.density_source_relabel F e,
    FreeFamily, free_relabel_source]

/-- Ordinary stability uses the same comparison graphs after an actual
relabeling of every forbidden source. -/
theorem stableWith_relabel_source_iff
    (F : ∀ i, KGraph k (C i)) (e : ∀ i, C i ≃ D i) (t : ℕ) :
    StableWith (fun i => (F i).relabel (e i)) t ↔ StableWith F t := by
  simp only [StableWith, nearExtremal_relabel_source_iff F e]

/-- The ordinary stability number, including infinity, is invariant
under actual relabelings of the forbidden graphs. -/
theorem stabilityNumber_relabel_source
    (F : ∀ i, KGraph k (C i)) (e : ∀ i, C i ≃ D i) :
    stabilityNumber (fun i => (F i).relabel (e i)) = stabilityNumber F :=
  stabilityNumber_eq_of_stableWith_iff _ _ (stableWith_relabel_source_iff F e)

end KGraph

namespace Structure

open KGraph

universe u v

variable {k : ℕ}

/-- Canonical finite vertex labels preserve the singleton family's
actual stability number. -/
theorem stabilityNumber_singleton_finiteTestOf {V : Type u}
    [Fintype V] [DecidableEq V] (G : KGraph k V) :
    stabilityNumber (fun _ : Unit => (finiteTestOf G).2) =
      stabilityNumber (fun _ : Unit => G) :=
  stabilityNumber_relabel_source (fun _ : Unit => G) (fun _ => Fintype.equivFin V)

section ThreeGraphTransfer

variable {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The concrete single three-graph at the explicitly computed threshold,
with its finite vertex type normalized to `Fin n`. -/
def stabilitySingleThreeGraph (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) : FiniteGraph 3 :=
  finiteTestOf (forbiddenGraph F hF (by decide) (forbiddenThreshold 3 C) le_rfl)

theorem stabilitySingleThreeGraph_edges_nonempty (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    (stabilitySingleThreeGraph F hF).2.edges.Nonempty := by
  have hH := (proposition_2_3.{u, v, 0} F hF (by decide)
    (forbiddenThreshold 3 C) le_rfl).2.2.2.2.1
  obtain ⟨e, he⟩ := hH
  exact ⟨e.image (Fintype.equivFin _), (mem_edges_relabel _ _ e).mpr he⟩

/-- The explicitly constructed single three-graph has exactly the same
ordinary stability number as the supplied finite family. -/
theorem stabilityNumber_stabilitySingleThreeGraph (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    stabilityNumber (fun _ : Unit => (stabilitySingleThreeGraph F hF).2) =
      stabilityNumber F := by
  exact (stabilityNumber_singleton_finiteTestOf
    (forbiddenGraph F hF (by decide) (forbiddenThreshold 3 C) le_rfl)).trans
      (stabilityNumber_eq_forbiddenGraph (r := 0) F hF (forbiddenThreshold 3 C) le_rfl).symm

/-- Every stability number already attained by a nonempty finite family
of nonempty finite three-graphs is attained by one actual three-graph. -/
theorem exists_single_threeGraph_same_stabilityNumber (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    ∃ (n : ℕ) (H : KGraph 3 (Fin n)), H.edges.Nonempty ∧
      stabilityNumber (fun _ : Unit => H) = stabilityNumber F :=
  ⟨(stabilitySingleThreeGraph F hF).1, (stabilitySingleThreeGraph F hF).2,
    stabilitySingleThreeGraph_edges_nonempty F hF,
    stabilityNumber_stabilitySingleThreeGraph F hF⟩

end ThreeGraphTransfer

/-- The precise finite-family input used to obtain any one desired
stability number, stated as an ordinary existence hypothesis. -/
theorem single_threeGraph_attainment_of_finiteFamily (t : ℕ∞)
    (hfamily : ∃ m : ℕ, 0 < m ∧ ∃ F : Fin m → FiniteGraph 3,
      (∀ i, (F i).2.edges.Nonempty) ∧ stabilityNumber (fun i => (F i).2) = t) :
    ∃ (n : ℕ) (H : KGraph 3 (Fin n)), H.edges.Nonempty ∧
      stabilityNumber (fun _ : Unit => H) = t := by
  obtain ⟨m, hm, F, hF, ht⟩ := hfamily
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨n, H, hH, hξ⟩ := exists_single_threeGraph_same_stabilityNumber (fun i => (F i).2) hF
  exact ⟨n, H, hH, hξ.trans ht⟩

/-- The full claimed spectrum follows if the original finite-family
attainment results are supplied for each positive finite value and infinity.
Those inputs remain explicit mathematical hypotheses in this theorem. -/
theorem corollary_1_2_from_finiteFamily_attainment
    (hfinite : ∀ t : ℕ∞, 0 < t → t < ⊤ →
      ∃ m : ℕ, 0 < m ∧ ∃ F : Fin m → FiniteGraph 3,
        (∀ i, (F i).2.edges.Nonempty) ∧ stabilityNumber (fun i => (F i).2) = t)
    (hinfinite : ∃ m : ℕ, 0 < m ∧ ∃ F : Fin m → FiniteGraph 3,
      (∀ i, (F i).2.edges.Nonempty) ∧ stabilityNumber (fun i => (F i).2) = ⊤) :
    ∀ t : ℕ∞, 0 < t → ∃ (n : ℕ) (H : KGraph 3 (Fin n)), H.edges.Nonempty ∧
      stabilityNumber (fun _ : Unit => H) = t := by
  intro t ht
  by_cases htop : t = ⊤
  · subst t
    exact single_threeGraph_attainment_of_finiteFamily ⊤ hinfinite
  · exact single_threeGraph_attainment_of_finiteFamily t
      (hfinite t ht (lt_top_iff_ne_top.mpr htop))

section ValueOne

/-- Any actual edge of a graph supplies an injective copy of the single-edge graph. -/
theorem edgeGraph_embeds_of_mem {V : Type u} [DecidableEq V]
    (G : KGraph k V) {e : Finset V} (he : e ∈ G.edges) :
    Nonempty (KGraph.Embedding (edgeGraph k) G) := by
  let b : Fin k ≃ e := (Finset.equivFinOfCardEq (G.uniform e he)).symm
  refine ⟨{ toFun := fun i => (b i).val
            injective := Subtype.val_injective.comp b.injective
            map_edge := ?_ }⟩
  intro s hs
  have hs' : s = Finset.univ := Finset.mem_singleton.mp hs
  subst s
  change KGraph.tupleEdge (fun i => (b i).val) ∈ G.edges
  rw [KGraph.tupleEdge_equiv e b]
  exact he

/-- Avoiding one edge forces the actual edge set to be empty. -/
theorem edges_eq_empty_of_free_edgeGraph {V : Type u} [DecidableEq V]
    (G : KGraph k V) (hfree : G.Free (edgeGraph k)) : G.edges = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  exact hfree (edgeGraph_embeds_of_mem G he)

/-- The ordinary Turán density of the actual one-edge forbidden graph is zero. -/
theorem density_single_edgeGraph (k : ℕ) :
    OrdinaryDensity.density (fun _ : Unit => edgeGraph k) = 0 := by
  have hedge : ∀ _ : Unit, (edgeGraph k).edges.Nonempty :=
    fun _ => ⟨Finset.univ, Finset.mem_singleton_self _⟩
  apply le_antisymm
  · apply OrdinaryDensity.density_le hedge
    intro d hd
    obtain ⟨n, _, G, hfree, hdG⟩ := hd.2.2 1
    have he := edges_eq_empty_of_free_edgeGraph G (hfree ())
    have hz : G.edgeDensity = 0 := by simp [KGraph.edgeDensity, he]
    simpa only [hz] using hdG
  · exact OrdinaryDensity.density_nonneg hedge

/-- Stability number one is achieved unconditionally by the actual
single-edge graph, at every uniformity. -/
theorem stabilityNumber_single_edgeGraph (k : ℕ) :
    stabilityNumber (fun _ : Unit => edgeGraph k) = 1 :=
  stabilityNumber_eq_one_of_density_zero _ (density_single_edgeGraph k)

/-- In particular the three-graph with precisely its one three-vertex
edge is an unconditional witness for stability number one. -/
theorem exists_single_threeGraph_stabilityNumber_one :
    ∃ (n : ℕ) (H : KGraph 3 (Fin n)), H.edges.Nonempty ∧
      stabilityNumber (fun _ : Unit => H) = 1 :=
  ⟨3, edgeGraph 3, ⟨Finset.univ, Finset.mem_singleton_self _⟩,
    stabilityNumber_single_edgeGraph 3⟩

end ValueOne

end Structure

end SingletonTransfer
