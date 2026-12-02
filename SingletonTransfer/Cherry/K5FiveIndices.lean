module

public import SingletonTransfer.Cherry.K5PairSystem

/-! An explicit injective ordering of five distinct indices. -/

@[expose] public section

namespace SingletonTransfer.Cherry

universe u
variable {I : Type u}

def fiveIndexEmbedding (i0 i1 i2 i3 i4 : I)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3) (h04 : i0 ≠ i4)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4)
    (h23 : i2 ≠ i3) (h24 : i2 ≠ i4) (h34 : i3 ≠ i4) : Fin 5 ↪ I where
  toFun := ![i0,i1,i2,i3,i4]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

end SingletonTransfer.Cherry
