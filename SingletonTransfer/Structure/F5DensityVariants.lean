module

public import SingletonTransfer.Structure.F5Density
public import SingletonTransfer.Density.TestHomomorphism
public import SingletonTransfer.Density.EmptyTests

/-!
# The cancellative forbidden pair and positive F₅ blowups

The pair is the actual five-vertex F₅ together with the actual four-vertex
K₄ minus one edge. Its ordinary density equals `2/9`. Every blowup of F₅
with nonempty, possibly unequal classes has the same density, using the proved finite
supersaturation and blowup theorem, with no external extremal input.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Constructions

open KGraph Structure Palette

/-- The two actual forbidden triple systems, retaining their original orders. -/
def cancellativeForbiddenGraph : Bool → FiniteGraph 3
  | false => ⟨5, f5⟩
  | true => ⟨4, k4Minus⟩

theorem cancellativeForbiddenGraph_edges_nonempty (b : Bool) :
    (cancellativeForbiddenGraph b).2.edges.Nonempty := by
  cases b
  · exact f5_edges_nonempty
  · exact k4Minus_edges_nonempty

theorem freeFamily_cancellativeForbiddenGraph_iff
    {V : Type*} [DecidableEq V] (G : KGraph 3 V) :
    FreeFamily (fun b => (cancellativeForbiddenGraph b).2) G ↔ G.Cancellative := by
  rw [cancellative_iff_free_f5_and_k4Minus]
  constructor
  · intro h
    exact ⟨h false, h true⟩
  · intro h b
    cases b
    · exact h.1
    · exact h.2

/-- The ordinary density of the concrete cancellative forbidden pair. -/
theorem density_cancellativeForbiddenGraph :
    OrdinaryDensity.density (fun b => (cancellativeForbiddenGraph b).2) = (2 / 9 : ℝ) := by
  apply le_antisymm
  · apply OrdinaryDensity.density_le cancellativeForbiddenGraph_edges_nonempty
    intro d hd
    have hdf : d ≤ OrdinaryDensity.density (fun _ : Unit => f5) := by
      apply OrdinaryDensity.le_density
      refine ⟨hd.1, hd.2.1, ?_⟩
      intro N
      obtain ⟨n, hn, G, hfree, hG⟩ := hd.2.2 N
      exact ⟨n, hn, G, fun _ => hfree false, hG⟩
    simpa only [density_f5] using hdf
  · have hfree : HomFreeFamily (fun b => (cancellativeForbiddenGraph b).2)
        (edgeGraph 3) := by
      intro b
      cases b
      · exact edgeGraph_three_homFree_f5
      · rintro ⟨f⟩
        exact edgeGraph_three_homFree_f5 ⟨f.comp f5ToK4Minus⟩
    calc
      (2 / 9 : ℝ) = (edgeGraph 3).uniformValue := uniformValue_edgeGraph_three.symm
      _ ≤ lagrangian (edgeGraph 3).toPalette :=
        (edgeGraph 3).uniformValue_le_lagrangian (by decide)
      _ ≤ _ := OrdinaryDensity.lagrangian_le_density_of_homFree
        cancellativeForbiddenGraph_edges_nonempty (edgeGraph 3) hfree

/-- Actual positive equal blowups of F₅ retain ordinary density `2/9`. -/
theorem density_f5_blowup (L : ℕ) (hL : 0 < L) :
    OrdinaryDensity.density (fun _ : Unit => f5.blowup L) = (2 / 9 : ℝ) := by
  have hB : ∀ _ : Unit, (f5.blowup L).edges.Nonempty := by
    intro _
    obtain ⟨e, he⟩ := f5_edges_nonempty
    exact ⟨_, (f5.blowupSection ⟨0, hL⟩).map_edge e he⟩
  have h := TestDensity.density_blowup_eq (fun _ : Unit => f5) (by decide)
    (fun _ => f5_edges_nonempty) L hL ∅
  rw [TestDensity.density_empty_eq_ordinary hB,
    TestDensity.density_empty_eq_ordinary (fun _ : Unit => f5_edges_nonempty)] at h
  exact h.trans density_f5

/-- Choose one actual vertex from each nonempty clone class of F₅. -/
def f5CloneSection {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → Fin 5) (hf : Function.Surjective f) : Embedding f5 (f5.clone f) where
  toFun := Function.surjInv hf
  injective := Function.injective_surjInv hf
  map_edge := by
    intro e he
    apply KGraph.mem_clone.mpr
    constructor
    · rw [Finset.card_image_of_injective _ (Function.injective_surjInv hf)]
      exact f5.uniform e he
    · simpa only [Finset.image_image, Function.comp_surjInv, Finset.image_id] using he

/-- Every finite blowup with nonempty, possibly unequal classes has the
same ordinary Turán density. Surjectivity is exactly class nonemptiness. -/
theorem density_f5_clone {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → Fin 5) (hf : Function.Surjective f) :
    OrdinaryDensity.density (fun _ : Unit => f5.clone f) = (2 / 9 : ℝ) := by
  have hC : ∀ _ : Unit, (f5.clone f).edges.Nonempty := by
    intro _
    obtain ⟨e, he⟩ := f5_edges_nonempty
    exact ⟨_, (f5CloneSection f hf).map_edge e he⟩
  apply le_antisymm
  · have h := TestDensity.singleton_density_le_of_homs (fun _ : Unit => f5)
      (f5.clone f) (by decide) (fun _ => f5_edges_nonempty) (hC ())
      (fun _ => ⟨f5.cloneProjection f⟩) ∅
    rw [TestDensity.density_empty_eq_ordinary hC,
      TestDensity.density_empty_eq_ordinary (fun _ : Unit => f5_edges_nonempty), density_f5] at h
    exact h
  · have hfree : (edgeGraph 3).HomFree (f5.clone f) := by
      rintro ⟨g⟩
      exact edgeGraph_three_homFree_f5 ⟨g.comp (f5CloneSection f hf).toHom⟩
    calc
      (2 / 9 : ℝ) = (edgeGraph 3).uniformValue := uniformValue_edgeGraph_three.symm
      _ ≤ lagrangian (edgeGraph 3).toPalette :=
        (edgeGraph 3).uniformValue_le_lagrangian (by decide)
      _ ≤ _ := OrdinaryDensity.lagrangian_le_density_of_homFree hC (edgeGraph 3) (fun _ => hfree)

end SingletonTransfer.Constructions
