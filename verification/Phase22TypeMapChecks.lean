module

public import SingletonTransfer.Regularity.TypeMapRegularity

/-! Kernel checks for actual locally injective type maps. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase22TypeMapChecks

open LocalVertices PartiteComplex FacePartition

private def typeMap (i : Fin 3) : Fin 2 := if i = 1 then 1 else 0
private def localFace : Finset (Fin 3) := {1, 2}
private def fullRelations (Y : Finset (Fin 2)) :
    Finset (LocalVertices (fun _ : Fin 2 => Fin 2) Y) := Finset.univ

example : ¬ Function.Injective typeMap := by decide

private theorem local_inj : Set.InjOn typeMap (↑localFace : Set (Fin 3)) := by decide

example : (localFace.image typeMap).card = 2 := by decide

/-- Both locally distinct types give four actual assignments. -/
example : (pullbackRelations typeMap fullRelations localFace).card = 4 := by
  rw [card_pullbackRelations]
  have hi : localFace.image typeMap = Finset.univ := by decide
  rw [hi]
  simp [fullRelations]

/-- The global map is allowed to identify two indices. Its relation image
then contains only assignments agreeing at the repeated type. -/
example : (pullbackRelations typeMap fullRelations Finset.univ).card = 4 ∧
    Fintype.card (LocalVertices (fun _ : Fin 3 => Fin 2) Finset.univ) = 8 := by
  constructor
  · rw [card_pullbackRelations]
    have hi : (Finset.univ : Finset (Fin 3)).image typeMap = Finset.univ := by decide
    rw [hi]
    simp [fullRelations]
  · simp

private theorem local_pos : 0 < localFace.card := by decide

local instance : DecidableEq (Fin 2) := Classical.decEq _
local instance : DecidableEq (Fin 3) := Classical.decEq _


/-- A genuine two-test regularity assertion transports on a locally
injective face despite the failure of global injectivity. -/
example (R : ∀ Y : Finset (Fin 2),
    Finset (LocalVertices (fun _ : Fin 2 => Fin 2) Y)) (d δ : ℝ)
    (hreg : RegularOn (R (localFace.image typeMap))
      (lowerDomain R (localFace.image typeMap))
      (FaceTest 2 (⟨localFace.image typeMap, rfl⟩ :
        Face (localFace.image typeMap).card (Fin 2))) d δ) :
    RegularOn (pullbackRelations typeMap R localFace)
      (lowerDomain (pullbackRelations typeMap R) localFace)
      (FaceTest 2 (⟨localFace, rfl⟩ : Face localFace.card (Fin 3))) d δ := by
  exact regularOn_pullbackRelations typeMap R localFace local_inj local_pos hreg

end SingletonTransfer.Regularity.Phase22TypeMapChecks
