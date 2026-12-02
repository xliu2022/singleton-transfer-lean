module

public import SingletonTransfer.Weighted.GraphExpansion

/-!
# The actual neighborhood decomposition in Tóth's product argument

The construction follows the finite argument in A. Tóth, *On the ultimate
categorical independence ratio*, Section 3.2 (2014):
https://real.mtak.hu/15684/1/ucir.pdf .
No product-expansion statement is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.GraphExpansion

attribute [local instance] Classical.propDecidable

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y]
  (G : X → X → Prop) (H : Y → Y → Prop) (U : Finset (X × Y))

def separated : Finset (X × Y) := U.filter fun p => p ∉ leftNeighbors G U

def joined : Finset (X × Y) := U.filter fun p => p ∈ leftNeighbors G U

def excess : Finset (X × Y) :=
  leftNeighbors G (separated G U) \ neighbors (product G H) U

def firstNeighborhood : Finset (X × Y) :=
  leftNeighbors G (separated G U) ∩ neighbors (product G H) U

def secondNeighborhood : Finset (X × Y) :=
  rightNeighbors H (joined G U ∪ excess G H U)

@[simp] theorem mem_separated (p : X × Y) :
    p ∈ separated G U ↔ p ∈ U ∧ p ∉ leftNeighbors G U := by simp [separated]

@[simp] theorem mem_joined (p : X × Y) :
    p ∈ joined G U ↔ p ∈ U ∧ p ∈ leftNeighbors G U := by simp [joined]

theorem separated_subset : separated G U ⊆ U := Finset.filter_subset _ _

theorem joined_subset : joined G U ⊆ U := Finset.filter_subset _ _

theorem separated_disjoint_joined : Disjoint (separated G U) (joined G U) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact ((mem_separated G U p).mp hp).2 ((mem_joined G U p).mp hq).2

theorem separated_union_joined : separated G U ∪ joined G U = U := by
  ext p
  simp only [Finset.mem_union, mem_separated, mem_joined]
  tauto

theorem separated_left_independent (y : Y) :
    Independent G (leftFiber (separated G U) y) := by
  intro x hx z hz hxz
  have hx' := (mem_separated G U (x, y)).mp ((mem_leftFiber _ y x).mp hx)
  have hz' := separated_subset G U ((mem_leftFiber _ y z).mp hz)
  exact hx'.2 ((mem_leftNeighbors G U (x, y)).mpr ⟨z, hz', hxz⟩)

theorem joined_right_independent (hind : Independent (product G H) U) (x : X) :
    Independent H (rightFiber (joined G U) x) := by
  intro y hy z hz hyz
  have hy' := joined_subset G U ((mem_rightFiber _ x y).mp hy)
  have hz' := (mem_joined G U (x, z)).mp ((mem_rightFiber _ x z).mp hz)
  obtain ⟨x', hx', hxx'⟩ := (mem_leftNeighbors G U (x, z)).mp hz'.2
  exact hind (x, y) hy' (x', z) hx' ⟨hxx', hyz⟩

theorem leftNeighbors_separated_disjoint (hG : Std.Symm G) :
    Disjoint (leftNeighbors G (separated G U)) U := by
  apply Finset.disjoint_left.mpr
  intro p hp hpU
  obtain ⟨x, hx, hpx⟩ := (mem_leftNeighbors G (separated G U) p).mp hp
  have hx' := (mem_separated G U (x, p.2)).mp hx
  apply hx'.2
  exact (mem_leftNeighbors G U (x, p.2)).mpr ⟨p.1, hpU, hG.symm _ _ hpx⟩

theorem joined_disjoint_excess (hG : Std.Symm G) :
    Disjoint (joined G U) (excess G H U) := by
  apply Finset.disjoint_left.mpr
  intro p hp he
  exact Finset.disjoint_left.mp (leftNeighbors_separated_disjoint G U hG)
    (Finset.mem_sdiff.mp he).1 (joined_subset G U hp)

theorem joined_or_excess_witness {p : X × Y}
    (hp : p ∈ joined G U ∪ excess G H U) : ∃ x, (x, p.2) ∈ U ∧ G p.1 x := by
  rcases Finset.mem_union.mp hp with hp | hp
  · exact (mem_leftNeighbors G U p).mp ((mem_joined G U p).mp hp).2
  · obtain ⟨x, hx, hpx⟩ :=
      (mem_leftNeighbors G (separated G U) p).mp (Finset.mem_sdiff.mp hp).1
    exact ⟨x, separated_subset G U hx, hpx⟩

theorem joined_excess_right_independent (hH : Std.Symm H)
    (hind : Independent (product G H) U) (x : X) :
    Independent H (rightFiber (joined G U ∪ excess G H U) x) := by
  intro y hy z hz hyz
  have hy' := (mem_rightFiber _ x y).mp hy
  have hz' := (mem_rightFiber _ x z).mp hz
  obtain ⟨a, ha, hxa⟩ := joined_or_excess_witness G H U hy'
  obtain ⟨b, hb, hxb⟩ := joined_or_excess_witness G H U hz'
  rcases Finset.mem_union.mp hy' with hyB | hyM
  · rcases Finset.mem_union.mp hz' with hzB | hzM
    · exact joined_right_independent G H U hind x y
        ((mem_rightFiber _ x y).mpr hyB) z ((mem_rightFiber _ x z).mpr hzB) hyz
    · exact (Finset.mem_sdiff.mp hzM).2
        ((mem_neighbors (product G H) U (x, z)).mpr ⟨(a, y), ha, hxa, hH.symm _ _ hyz⟩)
  · exact (Finset.mem_sdiff.mp hyM).2
      ((mem_neighbors (product G H) U (x, y)).mpr ⟨(b, z), hb, hxb, hyz⟩)

theorem firstNeighborhood_subset : firstNeighborhood G H U ⊆ neighbors (product G H) U :=
  Finset.inter_subset_right

theorem secondNeighborhood_subset : secondNeighborhood G H U ⊆ neighbors (product G H) U := by
  intro p hp
  obtain ⟨y, hy, hpy⟩ := (mem_rightNeighbors H _ p).mp hp
  obtain ⟨x, hx, hpx⟩ := joined_or_excess_witness G H U hy
  exact (mem_neighbors (product G H) U p).mpr ⟨(x, y), hx, hpx, hpy⟩

theorem first_second_disjoint (hG : Std.Symm G) (hH : Std.Symm H)
    (hind : Independent (product G H) U) :
    Disjoint (firstNeighborhood G H U) (secondNeighborhood G H U) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨x, hx, hpx⟩ := (mem_leftNeighbors G (separated G U) p).mp (Finset.mem_inter.mp hp).1
  have hxU := separated_subset G U hx
  obtain ⟨y, hy, hpy⟩ := (mem_rightNeighbors H _ p).mp hq
  rcases Finset.mem_union.mp hy with hyB | hyM
  · exact hind (x, p.2) hxU (p.1, y) (joined_subset G U hyB) ⟨hG.symm _ _ hpx, hpy⟩
  · exact (Finset.mem_sdiff.mp hyM).2
      ((mem_neighbors (product G H) U (p.1, y)).mpr ⟨(x, p.2), hxU, hpx, hH.symm _ _ hpy⟩)

end SingletonTransfer.GraphExpansion
