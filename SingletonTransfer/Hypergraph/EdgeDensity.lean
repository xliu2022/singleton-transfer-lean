module

public import SingletonTransfer.Hypergraph.Uniform
public import SingletonTransfer.Palette.Forbidden
public import SingletonTransfer.Weighted.EmpiricalSampling
public import Mathlib.Data.Finset.Powerset

/-!
# Ordinary edge density and homomorphism-free families

The finite density uses the standard denominator `choose(n,k)`. Its difference
from the value of the uniform vertex weighting is at most `choose(k,2)/n`.
All vertices, including isolated ones, remain in the finite vertex type.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

open scoped BigOperators

universe u v w z
variable {k : ℕ} {V : Type u} {W : Type v} {U : Type w}

def empty (k : ℕ) (V : Type u) : KGraph k V := ⟨∅, by simp⟩

@[simp] theorem empty_edges : (empty k V).edges = ∅ := rfl

instance : Inhabited (KGraph k V) := ⟨empty k V⟩

instance [DecidableEq V] : DecidableEq (KGraph k V) :=
  fun G H => decidable_of_iff (G.edges = H.edges)
    ⟨KGraph.ext, fun h => congrArg KGraph.edges h⟩

instance [Fintype V] [DecidableEq V] : Fintype (KGraph k V) :=
  Fintype.ofEquiv {E : Finset (Finset V) // ∀ e ∈ E, e.card = k}
    { toFun := fun E => ⟨E.val, E.property⟩
      invFun := fun G => ⟨G.edges, G.uniform⟩
      left_inv := fun _ => rfl
      right_inv := fun G => by cases G; rfl }

section Avoidance
variable [DecidableEq V] [DecidableEq W] [DecidableEq U]

def Free (G : KGraph k V) (F : KGraph k W) : Prop := ¬ Nonempty (Embedding F G)

def HomFree (G : KGraph k V) (F : KGraph k W) : Prop := ¬ Nonempty (Hom F G)

omit [DecidableEq W] in
theorem HomFree.free {G : KGraph k V} {F : KGraph k W} (hG : G.HomFree F) :
    G.Free F := fun ⟨f⟩ => hG ⟨f.toHom⟩

omit [DecidableEq U] in
theorem Free.precomp {G : KGraph k V} {H : KGraph k W} {F : KGraph k U}
    (hH : H.Free F) (f : Embedding G H) : G.Free F :=
  fun ⟨g⟩ => hH ⟨f.comp g⟩

omit [DecidableEq U] in
theorem HomFree.precomp {G : KGraph k V} {H : KGraph k W} {F : KGraph k U}
    (hH : H.HomFree F) (f : Hom G H) : G.HomFree F :=
  fun ⟨g⟩ => hH ⟨f.comp g⟩

omit [DecidableEq W] in
theorem empty_homFree {F : KGraph k W} (hF : F.edges.Nonempty) :
    (empty k V).HomFree F := by
  rintro ⟨f⟩
  obtain ⟨e, he⟩ := hF
  exact Finset.notMem_empty _ (f.map_edge e he)

omit [DecidableEq W] in
theorem empty_free {F : KGraph k W} (hF : F.edges.Nonempty) :
    (empty k V).Free F := (empty_homFree hF).free

end Avoidance

section Family
variable {ι : Type z} {C : ι → Type w} [∀ i, DecidableEq (C i)] [DecidableEq V]

def FreeFamily (F : ∀ i, KGraph k (C i)) (G : KGraph k V) : Prop :=
  ∀ i, G.Free (F i)

def HomFreeFamily (F : ∀ i, KGraph k (C i)) (G : KGraph k V) : Prop :=
  ∀ i, G.HomFree (F i)

omit [∀ i, DecidableEq (C i)] in
theorem HomFreeFamily.free {F : ∀ i, KGraph k (C i)} {G : KGraph k V}
    (hG : HomFreeFamily F G) : FreeFamily F G := fun i => (hG i).free

omit [∀ i, DecidableEq (C i)] in
theorem empty_freeFamily (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) :
    FreeFamily F (empty k V) := fun i => empty_free (hF i)

theorem homFreeFamily_iff_deficient [∀ i, Fintype (C i)] [Fintype V]
    (F : ∀ i, KGraph k (C i)) (G : KGraph k V) :
    HomFreeFamily F G ↔ Palette.Deficient (fun i => (F i).toPalette) G.toPalette := by
  simp only [HomFreeFamily, HomFree, Palette.Deficient, Palette.HomFree,
    hom_toPalette_iff]

end Family

section Density
variable [Fintype V] [DecidableEq V]

noncomputable def edgeDensity (G : KGraph k V) : ℝ :=
  (G.edges.card : ℝ) / (Fintype.card V).choose k

noncomputable def uniformValue (G : KGraph k V) : ℝ :=
  Palette.weightedValue G.toPalette (fun _ => 1 / (Fintype.card V : ℝ))

omit [DecidableEq V] in
theorem edges_card_le_choose (G : KGraph k V) :
    G.edges.card ≤ (Fintype.card V).choose k := by
  calc
    G.edges.card ≤ (Finset.univ.powersetCard k : Finset (Finset V)).card :=
      Finset.card_le_card (fun e he => Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ e, G.uniform e he⟩)
    _ = (Fintype.card V).choose k := by simp

omit [DecidableEq V] in
theorem edgeDensity_nonneg (G : KGraph k V) : 0 ≤ G.edgeDensity := by
  unfold edgeDensity
  positivity

omit [DecidableEq V] in
theorem edgeDensity_le_one (G : KGraph k V) : G.edgeDensity ≤ 1 := by
  exact div_le_one_of_le₀ (by exact_mod_cast G.edges_card_le_choose) (Nat.cast_nonneg _)

omit [DecidableEq V] in
@[simp] theorem edgeDensity_empty : (empty k V).edgeDensity = 0 := by
  simp [edgeDensity]

theorem uniformValue_eq (G : KGraph k V) :
    G.uniformValue = (k.factorial : ℝ) * G.edges.card / (Fintype.card V : ℝ) ^ k := by
  simp [uniformValue, Palette.weightedValue, card_toPalette, div_eq_mul_inv]

theorem uniformValue_nonneg (G : KGraph k V) : 0 ≤ G.uniformValue :=
  Palette.weightedValue_nonneg _ (fun _ => by positivity)

theorem uniformValue_le_lagrangian (G : KGraph k V) (hn : 0 < Fintype.card V) :
    G.uniformValue ≤ Palette.lagrangian G.toPalette := by
  apply Palette.weightedValue_le_lagrangian
  refine ⟨fun _ => by positivity, ?_⟩
  simp [Nat.ne_of_gt hn]

theorem uniformValue_eq_edgeDensity_mul (G : KGraph k V) (hk : k ≤ Fintype.card V) :
    G.uniformValue = G.edgeDensity *
      ((Fintype.card V).descFactorial k : ℝ) / (Fintype.card V : ℝ) ^ k := by
  have hc : ((Fintype.card V).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  rw [G.uniformValue_eq, edgeDensity, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  field_simp

theorem uniformValue_le_edgeDensity (G : KGraph k V) (hn : 0 < Fintype.card V)
    (hk : k ≤ Fintype.card V) : G.uniformValue ≤ G.edgeDensity := by
  have hp : (0 : ℝ) < (Fintype.card V : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hn) _
  have hf : ((Fintype.card V).descFactorial k : ℝ) / (Fintype.card V : ℝ) ^ k ≤ 1 :=
    (div_le_one hp).mpr (by exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) k)
  rw [G.uniformValue_eq_edgeDensity_mul hk, mul_div_assoc]
  exact mul_le_of_le_one_right G.edgeDensity_nonneg hf

/-- The collision estimate converts the standard normalization to the
uniform Lagrangian weighting with an explicit error vanishing as n grows. -/
theorem edgeDensity_sub_choose_div_le_uniformValue (G : KGraph k V)
    (hn : 0 < Fintype.card V) (hk : k ≤ Fintype.card V) :
    G.edgeDensity - (k.choose 2 : ℝ) / Fintype.card V ≤ G.uniformValue := by
  have hf := WeightedKernel.one_sub_choose_div_le_descFactorial_div_pow hn k
  have hmul := mul_le_mul_of_nonneg_left hf G.edgeDensity_nonneg
  have herr : 0 ≤ (k.choose 2 : ℝ) / Fintype.card V := by positivity
  have hrem := mul_nonneg (sub_nonneg.mpr G.edgeDensity_le_one) herr
  rw [G.uniformValue_eq_edgeDensity_mul hk, mul_div_assoc]
  nlinarith

end Density
end SingletonTransfer.KGraph
