module

public import SingletonTransfer.Ramsey.PartiteStructures
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fintype.Order

/-!
# Disjoint copies above every increasing choice of parts

The seed places a separate copy of an ordered partial face colouring above
each increasing selection of parts. A positive-size face records its copy
index, so the prescribed colours of different copies never conflict.
-/

@[expose] public section

namespace SingletonTransfer.Partite

universe u
variable {b N d : ℕ} {C : Type u}

/-- A vertex in part i remembers its copy and its original vertex. -/
abbrev SeedVertex (b N : ℕ) (i : Fin N) :=
  {z : (Fin b ↪o Fin N) × Fin b // z.1 z.2 = i}

/-- The natural copy of the original vertex set above a choice of parts. -/
def seedCopy (p : Fin b ↪o Fin N) : Fin b ↪ (Σ i, SeedVertex b N i) where
  toFun j := ⟨p j, ⟨(p, j), rfl⟩⟩
  inj' := by
    intro i j hij
    exact congrArg (fun x : Σ a, SeedVertex b N a => x.2.val.2) hij

@[simp] theorem seedCopy_fst (p : Fin b ↪o Fin N) (j : Fin b) :
    (seedCopy p j).1 = p j := rfl

/-- The image of a face in a specified copy of the seed. -/
def seedFace (z : (Fin b ↪o Fin N) × Face d (Fin b)) :
    Face d (Σ i, SeedVertex b N i) :=
  Face.map (seedCopy z.1) z.2

theorem seedFace_injective (hd : 0 < d) : Function.Injective
    (seedFace (b := b) (N := N) (d := d)) := by
  rintro ⟨p, s⟩ ⟨q, t⟩ h
  have hs : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; exact hd)
  obtain ⟨j, hj⟩ := hs
  have hmem : seedCopy p j ∈ (Face.map (seedCopy p) s).val :=
    Finset.mem_map.mpr ⟨j, hj, rfl⟩
  change Face.map (seedCopy p) s = Face.map (seedCopy q) t at h
  rw [h] at hmem
  obtain ⟨i, _hi, hij⟩ := Finset.mem_map.mp hmem
  have hpq : q = p :=
    congrArg (fun x : Σ a, SeedVertex b N a => x.2.val.1) hij
  subst q
  have hst : s = t := (Face.map (seedCopy p)).injective h
  subst t
  rfl

/-- Prescribe the original colours on each copy and leave other faces uncoloured. -/
noncomputable def seedColour (B : Face d (Fin b) → Option C) :
    Face d (Σ i, SeedVertex b N i) → Option C :=
  Function.extend seedFace (fun z => B z.2) (fun _ => none)

theorem seedColour_copy (hd : 0 < d) (B : Face d (Fin b) → Option C)
    (p : Fin b ↪o Fin N) (s : Face d (Fin b)) :
    seedColour (N := N) B (Face.map (seedCopy p) s) = B s :=
  (seedFace_injective hd).extend_apply (fun z => B z.2) (fun _ => none) (p, s)

end SingletonTransfer.Partite

