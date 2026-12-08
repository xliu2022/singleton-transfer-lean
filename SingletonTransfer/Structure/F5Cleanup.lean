module

public import SingletonTransfer.Structure.Cancellative
public import SingletonTransfer.Structure.CleanupEdit

/-!
# Actual cancellative cleanup of F₅-free sequences

The proved finite removal theorem deletes `o(n^3)` actual edges. The output
is cancellative by the concrete F₅ homomorphism characterization, with no
external cancellative approximation or representation premise.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Constructions

open KGraph Filter
open scoped Topology

/-- A concrete spanning cancellative subgraph chosen by minimum deletion. -/
def f5CancellativeCore {n : ℕ} (G : KGraph 3 (Fin n)) : KGraph 3 (Fin n) :=
  homFreeCore (fun _ : Unit => f5) (fun _ => f5_edges_nonempty) G

theorem f5CancellativeCore_subgraph {n : ℕ} (G : KGraph 3 (Fin n)) :
    (f5CancellativeCore G).edges ⊆ G.edges :=
  (homFreeCore_spec (fun _ : Unit => f5) (fun _ => f5_edges_nonempty) G).1

theorem f5CancellativeCore_cancellative {n : ℕ} (G : KGraph 3 (Fin n)) :
    (f5CancellativeCore G).Cancellative :=
  cancellative_of_homFree_f5
    ((homFreeCore_spec (fun _ : Unit => f5) (fun _ => f5_edges_nonempty) G).2.1 ())

theorem tendsto_f5CancellativeCore_deletion (N : ℕ → ℕ)
    (G : ∀ j, KGraph 3 (Fin (N j))) (hN : Tendsto N atTop atTop)
    (hG : ∀ j, (G j).Free f5) :
    Tendsto (fun j => (((G j).edges \ (f5CancellativeCore (G j)).edges).card : ℝ) /
      (N j : ℝ) ^ 3) atTop (𝓝 0) :=
  tendsto_homFreeCore_deletion (fun _ : Unit => f5) (by decide)
    (fun _ => f5_edges_nonempty) N G hN (fun j _ => hG j)

theorem tendsto_editDistance_f5CancellativeCore (N : ℕ → ℕ)
    (G : ∀ j, KGraph 3 (Fin (N j))) (hN : Tendsto N atTop atTop)
    (hG : ∀ j, (G j).Free f5) :
    Tendsto (fun j => editDistance (G j) (f5CancellativeCore (G j))) atTop (𝓝 0) :=
  tendsto_editDistance_homFreeCore (fun _ : Unit => f5) (by decide)
    (fun _ => f5_edges_nonempty) N G hN (fun j _ => hG j)

end SingletonTransfer.Constructions
