module

public import SingletonTransfer.Hypergraph.OneFreeCoordinate
public import SingletonTransfer.Palette.Embeddings
public import SingletonTransfer.Palette.Clone
public import SingletonTransfer.Weighted.IndependentSets

/-! Position-preserving completion degrees, with all palette inputs and distinct directed inputs. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open TestSystem Finset WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {V : Type u} {W : Type v} [Fintype V] [Fintype W]

def completionSet (P : Palette k V) (f : Fin k) (x : OtherPositions f → V) : Finset V :=
  univ.filter fun v => completeTuple f x v ∈ P.tuples

@[simp] theorem mem_completionSet (P : Palette k V) (f : Fin k)
    (x : OtherPositions f → V) (v : V) :
    v ∈ P.completionSet f x ↔ completeTuple f x v ∈ P.tuples := by
  simp only [completionSet,mem_filter,mem_univ,true_and]

/-- The directed finite-host condition tests distinct inputs at every completion position. -/
def HasMinCodegree (P : Palette k V) (d : ℝ) : Prop :=
  ∀ f (x : OtherPositions f → V), Function.Injective x → d ≤ (P.completionSet f x).card

/-- Palette codegree tests all inputs, including repeated and zero-mass colors. -/
def CompletionDegreeAtLeast (P : Palette k V) (w : V → ℝ) (d : ℝ) : Prop :=
  ∀ f (x : OtherPositions f → V), d ≤ mass w (P.completionSet f x)

theorem HasMinCodegree.mono {P : Palette k V} {d d' : ℝ}
    (hP : P.HasMinCodegree d) (hd : d' ≤ d) : P.HasMinCodegree d' :=
  fun f x hx => hd.trans (hP f x hx)

theorem CompletionDegreeAtLeast.mono {P : Palette k V} {w : V → ℝ} {d d' : ℝ}
    (hP : P.CompletionDegreeAtLeast w d) (hd : d' ≤ d) :
    P.CompletionDegreeAtLeast w d' := fun f x => hd.trans (hP f x)

theorem hasMinCodegree_zero (P : Palette k V) : P.HasMinCodegree 0 :=
  fun _ _ _ => Nat.cast_nonneg _

theorem completionDegreeAtLeast_zero (P : Palette k V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) : P.CompletionDegreeAtLeast w 0 :=
  fun _ _ => mass_nonneg hw _

theorem completionSet_card_le (P : Palette k V) (f : Fin k) (x : OtherPositions f → V) :
    (P.completionSet f x).card ≤ Fintype.card V := card_le_univ _

theorem Rainbow.completion_ne {P : Palette k V} (hP : P.Rainbow)
    {f : Fin k} {x : OtherPositions f → V} {v : V}
    (hv : v ∈ P.completionSet f x) (i : OtherPositions f) : v ≠ x i := by
  intro heq
  have hi := hP _ ((mem_completionSet P f x v).mp hv)
  have hfi : f = i.val := hi (by simpa only [completeTuple_free,completeTuple_other] using heq)
  exact i.property hfi.symm

theorem Rainbow.completion_injective {P : Palette k V} (hP : P.Rainbow)
    {f : Fin k} {x : OtherPositions f → V} {v : V}
    (hv : v ∈ P.completionSet f x) : Function.Injective x := by
  have hi := hP _ ((mem_completionSet P f x v).mp hv)
  intro i j hij
  apply Subtype.ext
  apply hi
  simpa only [completeTuple_other] using hij

theorem completionSet_clone (P : Palette k V) (g : W → V) (f : Fin k)
    (x : OtherPositions f → W) :
    (P.clone g).completionSet f x =
      univ.filter (fun w => g w ∈ P.completionSet f (g ∘ x)) := by
  ext w
  simp only [mem_completionSet,mem_filter,mem_univ,true_and,mem_clone,completeTuple_comp]

def cloneEmbedding (P : Palette k V) (g : W ↪ V) : Embedding (P.clone g) P :=
  ⟨g,g.injective,fun _ h => mem_clone.mp h⟩

theorem mass_completionSet_clone (P : Palette k V) (g : W → V) (w : W → ℝ)
    (f : Fin k) (x : OtherPositions f → W) :
    mass w ((P.clone g).completionSet f x) =
      mass (pushWeight g w) (P.completionSet f (g ∘ x)) := by
  classical
  rw [completionSet_clone]
  simp only [mass,pushWeight,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp

theorem CompletionDegreeAtLeast.clone {P : Palette k V} (g : W → V) {w : W → ℝ}
    {d : ℝ} (hP : P.CompletionDegreeAtLeast (pushWeight g w) d) :
    (P.clone g).CompletionDegreeAtLeast w d := by
  intro f x
  rw [mass_completionSet_clone]
  exact hP f (g ∘ x)

end SingletonTransfer.Palette
