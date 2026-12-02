module

public import SingletonTransfer.Hypergraph.OrderedConfigurations
public import Mathlib.Tactic.Linarith

/-!
# Explicit ordered reservoirs around every target index

There is one block of `M` positions before, between, and after the target
indices. Replacing any non-anchor target by a point in its preceding block
preserves the complete ordered shape. This also permits a different block
for every incidence without assumptions about its observation laws.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.OrderedReservoir

attribute [local instance] Classical.propDecidable

def order (h M : ℕ) : ℕ := (h+1)*(M+1)

def target (h M : ℕ) : Fin h ↪o Fin (order h M) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨i.val*(M+1)+M, by
      have hi : i.val+1 ≤ h := i.isLt
      have hm := Nat.mul_le_mul_right (M+1) hi
      dsimp only [order]
      nlinarith⟩)
    (by
      intro i j hij
      change i.val*(M+1)+M < j.val*(M+1)+M
      exact Nat.add_lt_add_right
        (Nat.mul_lt_mul_of_pos_right hij (Nat.succ_pos M)) M)

def block {h : ℕ} (M : ℕ) (g : Fin (h+1)) : Fin M ↪o Fin (order h M) :=
  OrderEmbedding.ofStrictMono
    (fun u => ⟨g.val*(M+1)+u.val, by
      have hg : g.val ≤ h := Nat.le_of_lt_succ g.isLt
      have hm := Nat.mul_le_mul_right (M+1) hg
      dsimp only [order]
      have hu := u.isLt
      nlinarith⟩)
    (by
      intro u v huv
      exact Nat.add_lt_add_left huv _)

theorem block_lt_target {h M : ℕ} (g : Fin (h+1)) (i : Fin h)
    (hgi : g.val ≤ i.val) (u : Fin M) : block M g u < target h M i := by
  change g.val*(M+1)+u.val < i.val*(M+1)+M
  have hm := Nat.mul_le_mul_right (M+1) hgi
  have hu := u.isLt
  omega

theorem target_lt_block {h M : ℕ} (i : Fin h) (g : Fin (h+1))
    (hig : i.val < g.val) (u : Fin M) : target h M i < block M g u := by
  change i.val*(M+1)+M < g.val*(M+1)+u.val
  have hm := Nat.mul_le_mul_right (M+1) hig
  nlinarith

theorem block_lt_block {h M : ℕ} (g g' : Fin (h+1))
    (hgg' : g < g') (u v : Fin M) : block M g u < block M g' v := by
  change g.val*(M+1)+u.val < g'.val*(M+1)+v.val
  have hm := Nat.mul_le_mul_right (M+1) hgg'
  have hu := u.isLt
  nlinarith

def replacement {h M : ℕ} (A : Finset (Fin h)) (u : Fin h → Fin M) :
    Fin h ↪o Fin (order h M) :=
  OrderEmbedding.ofStrictMono
    (fun i => if i ∈ A then target h M i else block M i.castSucc (u i))
    (by
      intro i j hij
      by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
      · simpa only [hi, hj, ite_true] using (target h M).strictMono hij
      · simpa only [hi, hj, ite_true, ite_false] using target_lt_block i j.castSucc hij (u j)
      · simpa only [hi, hj, ite_true, ite_false] using block_lt_target i.castSucc j hij.le (u i)
      · simpa only [hi, hj, ite_false] using block_lt_block i.castSucc j.castSucc hij (u i) (u j))

theorem replacement_of_mem {h M : ℕ} (A : Finset (Fin h)) (u : Fin h → Fin M)
    (i : Fin h) (hi : i ∈ A) : replacement A u i = target h M i := by
  change (if i ∈ A then target h M i else block M i.castSucc (u i)) = _
  rw [ite_eq_left hi]

theorem replacement_of_not_mem {h M : ℕ} (A : Finset (Fin h)) (u : Fin h → Fin M)
    (i : Fin h) (hi : i ∉ A) : replacement A u i = block M i.castSucc (u i) := by
  change (if i ∈ A then target h M i else block M i.castSucc (u i)) = _
  rw [ite_eq_right hi]

theorem pair_replacement {h M : ℕ} (p : Face 2 (Fin h)) (u : Fin h → Fin M) :
    Face.map (replacement p.val u).toEmbedding p = Face.map (target h M).toEmbedding p := by
  apply Subtype.ext
  ext v
  simp only [Face.map_val, Finset.mem_map, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, hv⟩
    exact ⟨i, hi, (replacement_of_mem p.val u i hi).symm.trans hv⟩
  · rintro ⟨i, hi, hv⟩
    exact ⟨i, hi, (replacement_of_mem p.val u i hi).trans hv⟩

theorem replacement_external {r M : ℕ} (p : Face 2 (Fin (r+2)))
    (u : Fin (r+2) → Fin M) (j : Fin r) :
    replacement p.val u (ObservationShape.external p j) =
      block M (ObservationShape.external p j).castSucc (u (ObservationShape.external p j)) :=
  replacement_of_not_mem p.val u _ (ObservationShape.external_not_mem p j)

end SingletonTransfer.Cherry.OrderedReservoir
