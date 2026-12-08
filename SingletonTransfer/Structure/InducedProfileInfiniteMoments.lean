module

public import SingletonTransfer.Structure.InducedProfileEdgeLaw
public import SingletonTransfer.Structure.InducedProfileMoments

/-!
# Recovery of every finite graph moment from the actual infinite law

All finite graphs, including graphs with isolated vertices, are covered.
The finite edge support is pulled back into the original vertex set before
restriction consistency is applied; no isolated-vertex convention is assumed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.InducedProfile

open MeasureTheory
attribute [local instance] Classical.propDecidable

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem exists_vertex_of_mem_support (f : V ↪ ℕ) (S : Finset (Edge k V))
    (x : support (S.map (edgeMap f))) : ∃ v : V, f v = x.val := by
  obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp x.property
  obtain ⟨e, _he, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨v, _hv, hfv⟩ := Finset.mem_image.mp hx
  exact ⟨v, hfv⟩

def supportPullback (f : V ↪ ℕ) (S : Finset (Edge k V)) :
    support (S.map (edgeMap f)) ↪ V where
  toFun x := Classical.choose (exists_vertex_of_mem_support f S x)
  inj' := by
    intro x y h
    apply Subtype.ext
    calc
      x.val = f (Classical.choose (exists_vertex_of_mem_support f S x)) :=
        (Classical.choose_spec (exists_vertex_of_mem_support f S x)).symm
      _ = f (Classical.choose (exists_vertex_of_mem_support f S y)) := congrArg f h
      _ = y.val := Classical.choose_spec (exists_vertex_of_mem_support f S y)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem supportPullback_spec (f : V ↪ ℕ) (S : Finset (Edge k V))
    (x : support (S.map (edgeMap f))) : f (supportPullback f S x) = x.val :=
  Classical.choose_spec (exists_vertex_of_mem_support f S x)

omit [Fintype V] in
theorem edgeMap_supportPullback_liftEdge (f : V ↪ ℕ) (S : Finset (Edge k V)) (e : S) :
    edgeMap (supportPullback f S)
        (liftEdge (support (S.map (edgeMap f))) (edgeMap f e.val)
          (edge_subset_support _
            ⟨edgeMap f e.val, Finset.mem_map.mpr ⟨e.val, e.property, rfl⟩⟩)) = e.val := by
  apply (edgeMap f).injective
  calc
    _ = edgeMap (Function.Embedding.subtype (· ∈ support (S.map (edgeMap f))))
        (liftEdge (support (S.map (edgeMap f))) (edgeMap f e.val)
          (edge_subset_support _
            ⟨edgeMap f e.val, Finset.mem_map.mpr ⟨e.val, e.property, rfl⟩⟩)) := by
      apply Subtype.ext
      simp only [edgeMap_val, Finset.image_image]
      congr 1
      funext x
      exact supportPullback_spec f S x
    _ = _ := edgeMap_liftEdge _ _ _

omit [Fintype V] in
theorem readEdges_restrict_supportPullback_all (f : V ↪ ℕ) (S : Finset (Edge k V))
    (A : Finset (Edge k V)) :
    (∀ e : S.map (edgeMap f),
      readEdges (S.map (edgeMap f)) (restrict (supportPullback f S) A) e = true) ↔ S ⊆ A := by
  constructor
  · intro h e he
    have hh := h ⟨edgeMap f e, Finset.mem_map.mpr ⟨e, he, rfl⟩⟩
    change decide (liftEdge _ _ _ ∈ restrict (supportPullback f S) A) = true at hh
    rw [decide_eq_true_eq, mem_restrict,
      edgeMap_supportPullback_liftEdge f S ⟨e, he⟩] at hh
    exact hh
  · intro h e
    rcases e with ⟨e, he⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    change decide (liftEdge _ _ _ ∈ restrict (supportPullback f S) A) = true
    rw [decide_eq_true_eq, mem_restrict,
      edgeMap_supportPullback_liftEdge f S ⟨a, ha⟩]
    exact h ha

/-- The event that every edge of the specified finite graph is present. -/
def homEvent (f : V ↪ ℕ) (S : Finset (Edge k V)) : Set (EdgeIndex k → Bool) :=
  {ω | ∀ e ∈ S, ω (edgeMap f e) = true}

omit [Fintype V] [DecidableEq V] in
theorem homEvent_eq_cylinder (f : V ↪ ℕ) (S : Finset (Edge k V)) :
    homEvent f S = cylinder (S.map (edgeMap f)) {z | ∀ e, z e = true} := by
  ext ω
  change (∀ e ∈ S, ω (edgeMap f e) = true) ↔
    (∀ e : S.map (edgeMap f), ω e.val = true)
  constructor
  · intro h e
    obtain ⟨a, ha, hea⟩ := Finset.mem_map.mp e.property
    rw [← hea]
    exact h a ha
  · intro h e he
    exact h ⟨edgeMap f e, Finset.mem_map.mpr ⟨e, he, rfl⟩⟩

/-- The constructed infinite law has exactly the original homomorphism
profile, for every finite graph and every embedding of its vertices. -/
theorem infiniteGraphLaw_homEvent (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (f : V ↪ ℕ) (S : Finset (Edge k V)) :
    infiniteGraphLaw p hp (homEvent f S) =
      ENNReal.ofReal (p (finiteTestOf (graph S))) := by
  let J := S.map (edgeMap f)
  let C : Set (J → Bool) := {z | ∀ e, z e = true}
  let F : Finset (Edge k (support J)) → ℝ :=
    fun A => @ite ℝ (readEdges J A ∈ C) (Classical.propDecidable _) 1 0
  have hm : MeasurableSet C := (Set.toFinite _).measurableSet
  have hcyl := infiniteGraphLaw_cylinder p hp J C hm
  have hr := expectation_restrict hp (supportPullback f S) F
  have he : (fun A : Finset (Edge k V) => F (restrict (supportPullback f S) A)) =
      (fun A => if S ⊆ A then (1 : ℝ) else 0) := by
    funext A
    by_cases hSA : S ⊆ A
    · have hall := (readEdges_restrict_supportPullback_all f S A).mpr hSA
      simp only [F, C, J, Set.mem_ofPred_eq, ite_eq_left hall, ite_eq_left hSA]
    · have hall : ¬ ∀ e, readEdges (S.map (edgeMap f))
          (restrict (supportPullback f S) A) e = true :=
        mt (readEdges_restrict_supportPullback_all f S A).mp hSA
      simp only [F, C, J, Set.mem_ofPred_eq, ite_eq_right hall, ite_eq_right hSA]
  have ht := congrArg (expectation p) he
  have hmoment := hr.symm.trans (ht.trans (expectation_contains hp S))
  exact (congrArg (infiniteGraphLaw p hp) (homEvent_eq_cylinder f S)).trans
    (hcyl.trans (congrArg ENNReal.ofReal hmoment))

theorem infiniteGraphLaw_graphMoment (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (f : V ↪ ℕ) (A : KGraph k V) :
    infiniteGraphLaw p hp (homEvent f (coordinates A)) = ENNReal.ofReal (p (finiteTestOf A)) := by
  rw [infiniteGraphLaw_homEvent p hp f, graph_coordinates]

end SingletonTransfer.Structure.InducedProfile
