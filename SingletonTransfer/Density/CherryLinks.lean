module

public import SingletonTransfer.Density.Cherry
public import SingletonTransfer.Hypergraph.TripleSlices
public import SingletonTransfer.Weighted.AlignedSampling

/-! Cherry tests are sums of actual ordered link rectangles at their common centre. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

open WeightedKernel
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] [DecidableEq V]

namespace CherryDensity

def leftTest : tests := ⟨{0,1},by decide⟩
def rightTest : tests := ⟨{0,2},by decide⟩

def leftValues (v a : V) : leftTest.val → V := fun i => if i.val = 0 then v else a
def rightValues (v b : V) : rightTest.val → V := fun i => if i.val = 0 then v else b

def leftSection (Q : TestSystem.Relations tests V) (v : V) : Finset V :=
  Finset.univ.filter fun a => leftValues v a ∈ Q leftTest

def rightSection (Q : TestSystem.Relations tests V) (v : V) : Finset V :=
  Finset.univ.filter fun b => rightValues v b ∈ Q rightTest

omit [Fintype V] [DecidableEq V] in
theorem triple_leftValues (v a b : V) :
    (fun i : leftTest.val => tripleTuple v (a,b) i.val) = leftValues v a := by
  funext i
  have hi : i.val = 0 ∨ i.val = 1 := by simpa only [leftTest,Finset.mem_insert,Finset.mem_singleton] using i.property
  change tripleTuple v (a,b) i.val = if i.val = 0 then v else a
  rcases hi with hi|hi <;> rw [hi] <;> rfl

omit [Fintype V] [DecidableEq V] in
theorem triple_rightValues (v a b : V) :
    (fun i : rightTest.val => tripleTuple v (a,b) i.val) = rightValues v b := by
  funext i
  have hi : i.val = 0 ∨ i.val = 2 := by simpa only [rightTest,Finset.mem_insert,Finset.mem_singleton] using i.property
  change tripleTuple v (a,b) i.val = if i.val = 0 then v else b
  rcases hi with hi|hi <;> rw [hi] <;> rfl

theorem mem_domain_triple (Q : TestSystem.Relations tests V) (v a b : V) :
    tripleTuple v (a,b) ∈ TestSystem.domain tests Q ↔ a ∈ leftSection Q v ∧ b ∈ rightSection Q v := by
  simp only [leftSection,rightSection,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [TestSystem.mem_domain]
  constructor
  · intro h
    simpa only [triple_leftValues,triple_rightValues] using And.intro (h leftTest) (h rightTest)
  · rintro ⟨hl,hr⟩ U
    have hU : U = leftTest ∨ U = rightTest := by
      have h : U.val = leftTest.val ∨ U.val = rightTest.val := by
        simpa only [tests,leftTest,rightTest,Finset.mem_insert,Finset.mem_singleton] using U.property
      exact h.imp Subtype.ext Subtype.ext
    rcases hU with rfl|rfl
    · simpa only [triple_leftValues] using hl
    · simpa only [triple_rightValues] using hr

end CherryDensity

namespace KGraph

def cherryLink (G : KGraph 3 V) (v : V) (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter fun ab => tripleTuple v ab ∈ G.toPalette.tuples

theorem cherryLink_card_eq_sum (G : KGraph 3 V) (v : V) (A B : Finset V) :
    ((G.cherryLink v A B).card : ℝ) =
      ∑ ab ∈ A ×ˢ B, indicator G.toPalette.tuples (tripleTuple v ab) := by
  simp only [cherryLink,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,indicator]
  apply Finset.sum_congr rfl
  intro ab _
  split_ifs <;> rfl

theorem cherry_domain_card (Q : TestSystem.Relations CherryDensity.tests V) :
    (TestSystem.domain CherryDensity.tests Q).card =
      ∑ v, (CherryDensity.leftSection Q v).card * (CherryDensity.rightSection Q v).card := by
  rw [card_triple_slices]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.card_product]
  congr 1
  ext ⟨a,b⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,
    CherryDensity.mem_domain_triple Q v a b]

theorem cherry_edgeCount (G : KGraph 3 V) (Q : TestSystem.Relations CherryDensity.tests V) :
    TestSystem.edgeCount G CherryDensity.tests Q =
      ∑ v, (G.cherryLink v (CherryDensity.leftSection Q v) (CherryDensity.rightSection Q v)).card := by
  rw [TestSystem.edgeCount,card_triple_slices]
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  ext ⟨a,b⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,cherryLink,Finset.mem_product,
    CherryDensity.mem_domain_triple Q v a b]

theorem testDense_cherry_of_links (G : KGraph 3 V) {d η : ℝ}
    (hlinks : ∀ v A B, d*(A.card : ℝ)*B.card - η*(Fintype.card V : ℝ)^2 ≤
      (G.cherryLink v A B).card) : G.TestDense CherryDensity.tests d η := by
  intro Q
  have h := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) =>
    hlinks v (CherryDensity.leftSection Q v) (CherryDensity.rightSection Q v))
  rw [cherry_domain_card,cherry_edgeCount,Nat.cast_sum,Nat.cast_sum]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  simp only [Nat.cast_mul]
  rw [Finset.mul_sum]
  have he : (Fintype.card V : ℝ)*(η*(Fintype.card V : ℝ)^2) =
      η*(Fintype.card V : ℝ)^3 := by ring
  rw [he] at h
  simpa only [mul_assoc] using h

end KGraph
end SingletonTransfer
