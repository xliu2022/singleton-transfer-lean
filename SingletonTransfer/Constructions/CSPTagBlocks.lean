module

public import SingletonTransfer.Constructions.EffectiveLinearHitter
public import SingletonTransfer.Constructions.FiniteCSP
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Uniform sizes and disjoint tag boxes for a finite CSP lift. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open Finset LinearBoxHitter

abbrev PotentialClause (k t q : ℕ) := (Fin k → Fin q) × (Fin k → Fin t)

/-- The denominator is fixed by the sizes, before the actual constraint system. -/
def liftDenominator (k t q : ℕ) : ℕ := (Fintype.card (PotentialClause k t q)+1)*(q+1)

def liftBlockOrder (k t q : ℕ) : ℕ :=
  8 * sampleMultiplier (t+1) (liftDenominator k t q) * (t+1)^2 *
    (liftDenominator k t q)^(t+1) + 1

def liftOrder (k t q : ℕ) : ℕ := hitterOrder (t+1) (liftDenominator k t q)

theorem liftDenominator_pos (k t q : ℕ) : 0 < liftDenominator k t q := by
  unfold liftDenominator
  positivity

theorem clauseCount_le_liftDenominator (k t q : ℕ) :
    Fintype.card (PotentialClause k t q) ≤ liftDenominator k t q := by
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))

theorem labelCount_le_liftDenominator (k t q : ℕ) : q ≤ liftDenominator k t q := by
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem liftOrder_pos (k t q : ℕ) : 0 < liftOrder k t q :=
  hitterOrder_pos (liftDenominator_pos k t q)

theorem liftOrder_eq_product (k t q : ℕ) :
    liftOrder k t q = liftDenominator k t q * liftBlockOrder k t q := rfl

def clauseTag {k t q : ℕ} (c : PotentialClause k t q) : Fin (liftDenominator k t q) :=
  ⟨(Fintype.equivFin _ c).val,
    (Fintype.equivFin _ c).isLt.trans_le (clauseCount_le_liftDenominator k t q)⟩

theorem clauseTag_injective (k t q : ℕ) :
    Function.Injective (clauseTag (k := k) (t := t) (q := q)) := by
  intro c d h
  have hv := congrArg (fun z : Fin (liftDenominator k t q) => z.val) h
  exact (Fintype.equivFin _).injective (Fin.ext hv)

def tagEquiv (k t q : ℕ) :
    Fin (liftDenominator k t q) × Fin (liftBlockOrder k t q) ≃ Fin (liftOrder k t q) :=
  finProdFinEquiv.trans (finCongr (liftOrder_eq_product k t q).symm)

def tagBlock {k t q : ℕ} (c : PotentialClause k t q) : Finset (Fin (liftOrder k t q)) :=
  univ.image (fun j : Fin (liftBlockOrder k t q) => tagEquiv k t q (clauseTag c,j))

theorem mem_tagBlock_iff {k t q : ℕ} (c : PotentialClause k t q)
    (z : Fin (liftOrder k t q)) :
    z ∈ tagBlock c ↔
      ((tagEquiv k t q).symm z).1 =
        clauseTag c := by
  simp only [tagBlock, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j,rfl⟩
    exact congrArg Prod.fst ((tagEquiv k t q).symm_apply_apply (clauseTag c,j))
  · intro h
    refine ⟨((tagEquiv k t q).symm z).2, ?_⟩
    rw [← h]
    exact (tagEquiv k t q).apply_symm_apply z

theorem tagBlock_card {k t q : ℕ} (c : PotentialClause k t q) :
    (tagBlock c).card = liftBlockOrder k t q := by
  rw [tagBlock, card_image_of_injective]
  · simp
  · intro a b h
    exact congrArg Prod.snd ((tagEquiv k t q).injective h)

theorem tagBlock_large {k t q : ℕ} (c : PotentialClause k t q) :
    liftOrder k t q ≤ liftDenominator k t q * (tagBlock c).card := by
  rw [tagBlock_card, liftOrder_eq_product]

theorem clause_eq_of_common_tag {k t q : ℕ} {c d : PotentialClause k t q}
    {z : Fin (liftOrder k t q)} (hc : z ∈ tagBlock c) (hd : z ∈ tagBlock d) : c = d := by
  apply clauseTag_injective k t q
  exact (mem_tagBlock_iff c z).mp hc |>.symm.trans ((mem_tagBlock_iff d z).mp hd)

/-- An actual finite set of rows, linear even when the tag coordinate is included. -/
def liftRows (k t q : ℕ) : Finset (Fin (t+1) → Fin (liftOrder k t q)) :=
  effectiveHitter (t+1) (liftDenominator k t q) (Nat.succ_pos t) (liftDenominator_pos k t q)

theorem liftRows_spec (k t q : ℕ) :
    IsHitter (liftDenominator k t q) (liftRows k t q) :=
  effectiveHitter_spec _ _ _ _

end SingletonTransfer.FiniteCSP
