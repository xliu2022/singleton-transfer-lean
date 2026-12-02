module

public import SingletonTransfer.Hypergraph.OrderedConfigurations
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Tactic.FinCases

/-! The three ordered gaps of an actual pair, with exact single-slot configurations. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

universe u
attribute [local instance] Classical.propDecidable

namespace Face

variable {I : Type u} [LinearOrder I]

def lower (p : Face 2 I) : I := p.val.orderEmbOfFin p.property 0
def upper (p : Face 2 I) : I := p.val.orderEmbOfFin p.property 1

theorem lower_lt_upper (p : Face 2 I) : p.lower < p.upper :=
  (p.val.orderEmbOfFin p.property).strictMono (by decide)

theorem pair_val (p : Face 2 I) : p.val = {p.lower, p.upper} := by
  have h := Finset.map_orderEmbOfFin_univ p.val p.property
  calc
    p.val = _ := h.symm
    _ = _ := by
      ext x
      simp only [Finset.univ_fin2, Finset.map_insert, Finset.map_singleton,
        RelEmbedding.coe_toEmbedding, Finset.mem_insert, Finset.mem_singleton, lower, upper]

theorem mem_pair_iff (p : Face 2 I) (i : I) :
    i ∈ p.val ↔ i = p.lower ∨ i = p.upper := by
  rw [p.pair_val]
  simp only [Finset.mem_insert, Finset.mem_singleton]

def InGap (p : Face 2 I) (g : Fin 3) (x : I) : Prop :=
  (∀ i : Fin 2, i.castSucc < g → p.val.orderEmbOfFin p.property i < x) ∧
    (∀ i : Fin 2, g ≤ i.castSucc → x < p.val.orderEmbOfFin p.property i)

theorem inGap_zero_iff (p : Face 2 I) (x : I) : p.InGap 0 x ↔ x < p.lower := by
  constructor
  · intro h
    exact h.2 0 (by decide)
  · intro h
    constructor
    · intro i hi
      exact (not_lt_of_ge (Fin.zero_le _) hi).elim
    · intro i _
      exact h.trans_le ((p.val.orderEmbOfFin p.property).monotone (Fin.zero_le i))

theorem inGap_one_iff (p : Face 2 I) (x : I) :
    p.InGap 1 x ↔ p.lower < x ∧ x < p.upper := by
  constructor
  · intro h
    exact ⟨h.1 0 (by decide), h.2 1 (by decide)⟩
  · rintro ⟨hl,hu⟩
    constructor
    · intro i hi
      fin_cases i
      · exact hl
      · exact (lt_irrefl (1 : Fin 3) hi).elim
    · intro i hi
      fin_cases i
      · exact (not_le_of_gt (show (0 : Fin 3) < 1 by decide) hi).elim
      · exact hu

theorem inGap_two_iff (p : Face 2 I) (x : I) : p.InGap 2 x ↔ p.upper < x := by
  constructor
  · intro h
    exact h.1 1 (by decide)
  · intro h
    constructor
    · intro i _
      exact ((p.val.orderEmbOfFin p.property).monotone (Fin.le_last i)).trans_lt h
    · intro i hi
      fin_cases i <;> simp at hi

def singleConfiguration (p : Face 2 I) (g : Fin 3) (x : I) (hx : p.InGap g x) : Fin 3 ↪o I :=
  OrderEmbedding.ofStrictMono (g.insertNth x (p.val.orderEmbOfFin p.property))
    ((Fin.strictMono_insertNth_iff _ _ _).mpr
      ⟨(p.val.orderEmbOfFin p.property).strictMono, hx⟩)

def singleShape (g : Fin 3) : Face 2 (Fin 3) :=
  Face.ofOrderEmbedding (Fin.succAboveOrderEmb g)

theorem singleConfiguration_at_free (p : Face 2 I) (g : Fin 3) (x : I)
    (hx : p.InGap g x) : singleConfiguration p g x hx g = x := by
  change Fin.insertNth (α := fun _ : Fin 3 => I) g x (p.val.orderEmbOfFin p.property) g = x
  exact Fin.insertNth_apply_same (α := fun _ : Fin 3 => I) _ _ _

theorem singleConfiguration_pair (p : Face 2 I) (g : Fin 3) (x : I)
    (hx : p.InGap g x) :
    Face.map (singleConfiguration p g x hx).toEmbedding (singleShape g) = p := by
  rw [singleShape, Face.map_ofOrderEmbedding]
  have he : (Fin.succAboveOrderEmb g).trans (singleConfiguration p g x hx) =
      p.val.orderEmbOfFin p.property := by
    ext i
    change Fin.insertNth (α := fun _ : Fin 3 => I) g x
      (p.val.orderEmbOfFin p.property) (g.succAbove i) = _
    exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => I) _ _ _ _
  rw [he]
  apply Subtype.ext
  exact Finset.map_orderEmbOfFin_univ p.val p.property

theorem external_singleShape (g : Fin 3) (j : Fin 1) :
    ObservationShape.external (singleShape g) j = g := by
  let f : Fin 1 ↪o Fin 3 := OrderEmbedding.ofStrictMono (fun _ => g)
    (by intro a b hab; exact ((ne_of_lt hab) (Subsingleton.elim a b)).elim)
  have he : f = ObservationShape.external (singleShape g) := by
    apply Finset.orderEmbOfFin_unique'
    intro i
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hg
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hg
    exact Fin.succAbove_ne g a ha
  exact congrArg (fun z : Fin 1 ↪o Fin 3 => z j) he.symm

end Face
end SingletonTransfer
