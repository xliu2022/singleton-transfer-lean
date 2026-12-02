module

public import SingletonTransfer.Hypergraph.GeneralCodegree

/-! The single full block of all coordinates other than one designated position. -/

@[expose] public section

namespace SingletonTransfer.TestSystem

open Finset

universe u
variable {k : ℕ} {V : Type u}

def fullBlock (f : Fin k) : TestSystem k := {univ.erase f}

theorem fullBlock_avoids (f : Fin k) : Avoids (fullBlock f) f := by
  intro U hU
  have h : U = univ.erase f := mem_singleton.mp hU
  rw [h]
  exact notMem_erase _ _

theorem fullBlock_covers (f : Fin k) : CoversOthers (fullBlock f) f := by
  intro i
  exact ⟨univ.erase f,mem_singleton_self _,mem_erase.mpr ⟨i.property,mem_univ _⟩⟩

def fullBlockPosition (f : Fin k) (U : fullBlock f) (i : U.val) : OtherPositions f :=
  ⟨i.val,by
    have hU : U.val = univ.erase f := mem_singleton.mp U.property
    have hi : i.val ∈ univ.erase f := by simpa only [hU] using i.property
    exact (mem_erase.mp hi).1⟩

@[simp] theorem fullBlockPosition_val (f : Fin k) (U : fullBlock f) (i : U.val) :
    (fullBlockPosition f U i).val = i.val := rfl

section Finite
variable [Fintype V] [DecidableEq V]

def fullBlockRelations (f : Fin k) (K : Finset (OtherPositions f → V)) :
    Relations (fullBlock f) V :=
  fun U => K.image (fun x => x ∘ fullBlockPosition f U)

@[simp] theorem prefixDomain_fullBlockRelations (f : Fin k)
    (K : Finset (OtherPositions f → V)) :
    prefixDomain (fullBlock f) (fullBlockRelations f K) f (fullBlock_avoids f) = K := by
  ext x
  rw [mem_prefixDomain]
  constructor
  · intro hx
    let U : fullBlock f := ⟨univ.erase f,mem_singleton_self _⟩
    obtain ⟨y,hy,heq⟩ := mem_image.mp (hx U)
    have hxy : y = x := by
      funext i
      have h := congrFun heq (⟨i.val,mem_erase.mpr ⟨i.property,mem_univ _⟩⟩ : U.val)
      exact h
    exact hxy ▸ hy
  · intro hx U
    exact mem_image.mpr ⟨x,hx,rfl⟩

theorem domain_card_fullBlockRelations (f : Fin k)
    (K : Finset (OtherPositions f → V)) :
    (domain (fullBlock f) (fullBlockRelations f K)).card = Fintype.card V * K.card := by
  rw [card_domain_eq _ f (fullBlock_avoids f),prefixDomain_fullBlockRelations]

theorem edgeCount_fullBlockRelations (G : KGraph k V) (f : Fin k)
    (K : Finset (OtherPositions f → V)) :
    edgeCount G (fullBlock f) (fullBlockRelations f K) =
      ∑ x ∈ K, (G.completions f x).card := by
  rw [G.edgeCount_eq_sum_completions _ f (fullBlock_avoids f),prefixDomain_fullBlockRelations]

end Finite
end SingletonTransfer.TestSystem
