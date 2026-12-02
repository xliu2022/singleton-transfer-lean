module

public import SingletonTransfer.Cherry.EvaluationNaturality
public import SingletonTransfer.Cherry.OrderedReservoir

/-! One fixed five-index reference law is shared by every source order. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.ReferenceShape

attribute [local instance] Classical.propDecidable

def pair {n : ℕ} (hn : 5 ≤ n) : Face 2 (Fin n) :=
  Face.map (Fin.castLEOrderEmb hn).toEmbedding Face.threeGapShape

def external {n : ℕ} (hn : 5 ≤ n) : Fin 3 → Fin n :=
  fun g => Fin.castLEOrderEmb hn (Face.threeGapExternal g)

def triple {n : ℕ} (hn : 5 ≤ n) : Face 3 (Fin n) :=
  Face.ofOrderEmbedding (Fin.castLEOrderEmb (show 3 ≤ n by omega))

theorem inGap {n : ℕ} (hn : 5 ≤ n) (g : Fin 3) : (pair hn).InGap g (external hn g) := by
  apply Face.InGap.map (f := Fin.castLEOrderEmb hn)
  fin_cases g
  · change Face.threeGapShape.InGap 0 0
    rw [Face.inGap_zero_iff]
    change (0 : Fin 5) < Face.threeGapShape.lower
    norm_num [Face.lower, Face.threeGapShape, Face.orderEmbOfFin_ofOrderEmbedding,
      Face.threeGapAnchors]
  · change Face.threeGapShape.InGap 1 2
    rw [Face.inGap_one_iff]
    change Face.threeGapShape.lower < (2 : Fin 5) ∧ (2 : Fin 5) < Face.threeGapShape.upper
    norm_num [Face.lower, Face.upper, Face.threeGapShape, Face.orderEmbOfFin_ofOrderEmbedding,
      Face.threeGapAnchors]
  · change Face.threeGapShape.InGap 2 4
    rw [Face.inGap_two_iff]
    change Face.threeGapShape.upper < (4 : Fin 5)
    norm_num [Face.upper, Face.threeGapShape, Face.orderEmbOfFin_ofOrderEmbedding,
      Face.threeGapAnchors]

theorem pair_cast {n m : ℕ} (hn : 5 ≤ n) (hnm : n ≤ m) :
    Face.map (Fin.castLEOrderEmb hnm).toEmbedding (pair hn) = pair (hn.trans hnm) := by
  rw [pair, Face.map_comp]
  apply congrArg (fun f : Fin 5 ↪ Fin m => Face.map f Face.threeGapShape)
  ext i
  rfl

theorem external_cast {n m : ℕ} (hn : 5 ≤ n) (hnm : n ≤ m) :
    (Fin.castLEOrderEmb hnm) ∘ external hn = external (hn.trans hnm) := rfl

theorem triple_cast {n m : ℕ} (hn : 5 ≤ n) (hnm : n ≤ m) :
    Face.map (Fin.castLEOrderEmb hnm).toEmbedding (triple hn) = triple (hn.trans hnm) := by
  rw [triple, Face.map_ofOrderEmbedding]
  apply congrArg Face.ofOrderEmbedding
  ext i
  rfl

theorem five_le_order {h B : ℕ} (hh : 2 ≤ h) (hB : 1 ≤ B) :
    5 ≤ OrderedReservoir.order h B := by
  have h := Nat.mul_le_mul (show 3 ≤ h+1 by omega) (show 2 ≤ B+1 by omega)
  exact (show 5 ≤ 3*2 by decide).trans h

end SingletonTransfer.Cherry.ReferenceShape
