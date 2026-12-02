module

public import SingletonTransfer.Constructions.CSPTagBlocks

/-! The actual tagged linear lift of every ordered finite constraint. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open Finset LinearBoxHitter

variable {k t q : ℕ}

def rowClause (x : Fin k → Fin t) (r : Fin (t+1) → Fin (liftOrder k t q)) :
    Fin k → Fin t × Fin (liftOrder k t q) := fun i => (x i,r (x i).castSucc)

def rowsForClause (c : PotentialClause k t q) :
    Finset (Fin (t+1) → Fin (liftOrder k t q)) :=
  (liftRows k t q).filter (fun r => r (Fin.last t) ∈ tagBlock c)

def linearLift (C : System k (Fin t) (Fin q)) :
    System k (Fin t × Fin (liftOrder k t q)) (Fin q) where
  relations ℓ := (C.relations ℓ).biUnion (fun x => (rowsForClause (ℓ,x)).image (rowClause x))
  injective := by
    intro ℓ y hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    obtain ⟨r,_hr,rfl⟩ := mem_image.mp hy
    intro i j hij
    exact C.injective ℓ x hx (congrArg Prod.fst hij)

theorem mem_linearLift (C : System k (Fin t) (Fin q))
    (ℓ : Fin k → Fin q) (y : Fin k → Fin t × Fin (liftOrder k t q)) :
    y ∈ (linearLift C).relations ℓ ↔
      ∃ x ∈ C.relations ℓ, ∃ r ∈ liftRows k t q,
        r (Fin.last t) ∈ tagBlock (ℓ,x) ∧ rowClause x r = y := by
  simp only [linearLift, mem_biUnion, mem_image, rowsForClause, mem_filter]
  constructor
  · rintro ⟨x,hx,r,⟨hr,htag⟩,he⟩
    exact ⟨x,hx,r,hr,htag,he⟩
  · rintro ⟨x,hx,r,hr,htag,he⟩
    exact ⟨x,hx,r,⟨hr,htag⟩,he⟩

theorem linearLift_hom (C : System k (Fin t) (Fin q)) :
    (linearLift C).Hom C Prod.fst := by
  intro ℓ y hy
  obtain ⟨x,hx,r,_,_,rfl⟩ := (mem_linearLift C ℓ y).mp hy
  exact hx

theorem second_eq_row_of_mem_support {x : Fin k → Fin t}
    {r : Fin (t+1) → Fin (liftOrder k t q)} {v : Fin t × Fin (liftOrder k t q)}
    (hv : v ∈ System.support (rowClause x r)) : v.2 = r v.1.castSucc := by
  obtain ⟨i,rfl⟩ := (System.mem_support _ _).mp hv
  rfl

/-- Shared lifted vertices inject into the coordinates where the two rows agree. -/
theorem rowClause_intersection_card_le (x y : Fin k → Fin t)
    (r s : Fin (t+1) → Fin (liftOrder k t q)) :
    ((System.support (rowClause x r)) ∩ (System.support (rowClause y s))).card ≤
      (agreement r s).card := by
  apply card_le_card_of_injOn (fun v : Fin t × Fin (liftOrder k t q) => v.1.castSucc)
  · intro v hv
    have hr := second_eq_row_of_mem_support (mem_inter.mp hv).1
    have hs := second_eq_row_of_mem_support (mem_inter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _, hr.symm.trans hs⟩
  · intro v hv w hw he
    have hfirst : v.1 = w.1 := Fin.castSucc_inj.mp he
    apply Prod.ext hfirst
    rw [second_eq_row_of_mem_support (mem_inter.mp hv).1,
      second_eq_row_of_mem_support (mem_inter.mp hw).1, hfirst]

theorem linearLift_isLinear (C : System k (Fin t) (Fin q)) : (linearLift C).IsLinear := by
  intro ℓ z hz ℓ' z' hz' hne
  obtain ⟨x,hx,r,hr,htag,rfl⟩ := (mem_linearLift C ℓ z).mp hz
  obtain ⟨y,hy,s,hs,htag',rfl⟩ := (mem_linearLift C ℓ' z').mp hz'
  have hrs : r ≠ s := by
    intro he
    subst s
    have hc : (ℓ,x) = (ℓ',y) := clause_eq_of_common_tag htag htag'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc
    exact hne rfl
  have hbound := (rowClause_intersection_card_le x y r s).trans
    ((liftRows_spec k t q).1 r hr s hs hrs)
  have he : @Inter.inter _ (@Finset.instInter _ (Classical.decEq _))
      (System.support (rowClause x r)) (System.support (rowClause y s)) =
      (System.support (rowClause x r)) ∩ (System.support (rowClause y s)) := by
    ext v
    simp
  change (@Inter.inter _ (@Finset.instInter _ (Classical.decEq _))
    (System.support (rowClause x r)) (System.support (rowClause y s))).card ≤ 1
  rw [he]
  exact hbound

end SingletonTransfer.FiniteCSP
