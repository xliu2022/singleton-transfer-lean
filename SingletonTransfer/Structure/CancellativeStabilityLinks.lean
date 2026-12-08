module

public import SingletonTransfer.Structure.CancellativePairCovered
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Actual link graphs in cancellative triple systems

These are the finite link constructions used in the stability proof. Links
of vertices in a covered pair have disjoint edge sets. Two edges of one
link cannot be completed to a triangle in any union of links. Consequently
every triangle in the link union has three distinct anchor colors.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Constructions
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} [DecidableEq V]

/-- The actual ordinary graph whose edges complete a fixed vertex to a triple. -/
def tripleLink (H : KGraph 3 V) (x : V) : SimpleGraph V where
  Adj a b := {x, a, b} ∈ H.edges
  symm := ⟨by
    intro a b h
    convert h using 1
    ext y
    simp
    tauto⟩
  loopless := ⟨by
    intro a h
    exact (Finset.card_triple_eq_three_iff.mp (H.uniform _ h)).2.2 rfl⟩

@[simp] theorem tripleLink_adj (H : KGraph 3 V) (x a b : V) :
    (H.tripleLink x).Adj a b ↔ {x, a, b} ∈ H.edges := Iff.rfl

/-- The ordinary union graph of the links at an actual finite set of anchors. -/
def tripleLinkUnion (H : KGraph 3 V) (s : Finset V) : SimpleGraph V where
  Adj a b := ∃ x ∈ s, (H.tripleLink x).Adj a b
  symm := ⟨by
    rintro a b ⟨x, hx, hab⟩
    exact ⟨x, hx, hab.symm⟩⟩
  loopless := ⟨by
    rintro a ⟨x, _, h⟩
    exact (H.tripleLink x).irrefl h⟩

@[simp] theorem tripleLinkUnion_adj (H : KGraph 3 V) (s : Finset V) (a b : V) :
    (H.tripleLinkUnion s).Adj a b ↔ ∃ x ∈ s, {x, a, b} ∈ H.edges := Iff.rfl

theorem tripleLink_not_adj_anchor (H : KGraph 3 V) (x b : V) :
    ¬ (H.tripleLink x).Adj x b := by
  intro h
  exact (Finset.card_triple_eq_three_iff.mp (H.uniform _ h)).1 rfl

/-- Distinct completions of a pair cannot occur together in any edge. -/
theorem Cancellative.completions_not_covered {H : KGraph 3 V} (hH : H.Cancellative)
    {a b x y : V} (hx : {a, b, x} ∈ H.edges) (hy : {a, b, y} ∈ H.edges)
    (z : V) : {x, y, z} ∉ H.edges := by
  intro hz
  exact hH.homFree_f5 ⟨f5HomOfEdges H a b x y z hx hy hz⟩

/-- Vertices in one actual covered pair have disjoint ordinary link graphs. -/
theorem Cancellative.tripleLink_disjoint_of_covered {H : KGraph 3 V}
    (hH : H.Cancellative) {x y z : V} (hxyz : {x, y, z} ∈ H.edges) :
    Disjoint (H.tripleLink x) (H.tripleLink y) := by
  rw [← SimpleGraph.disjoint_edgeSet, Set.disjoint_left]
  intro e hx hy
  induction e using Sym2.ind with
  | _ a b =>
    have hxa : {a, b, x} ∈ H.edges :=
      (triple_mem_rotate H x a b).mp (by simpa using hx)
    have hya : {a, b, y} ∈ H.edges :=
      (triple_mem_rotate H y a b).mp (by simpa using hy)
    exact hH.completions_not_covered hxa hya z hxyz

/-- Two incident edges of one color cannot close a triangle in the union graph. -/
theorem Cancellative.tripleLink_no_two_color_triangle {H : KGraph 3 V}
    (hH : H.Cancellative) (s : Finset V) {x a b c : V}
    (hab : (H.tripleLink x).Adj a b) (hac : (H.tripleLink x).Adj a c) :
    ¬ (H.tripleLinkUnion s).Adj b c := by
  rintro ⟨y, _, hbc⟩
  exact hH.completions_not_covered hab hac y ((triple_mem_rotate H y b c).mp hbc)

/-- The anchor colors on two incident edges of a triangle are different. -/
theorem Cancellative.tripleLink_triangle_colors_ne {H : KGraph 3 V}
    (hH : H.Cancellative) (s : Finset V) {x y a b c : V}
    (hab : (H.tripleLink x).Adj a b) (hac : (H.tripleLink y).Adj a c)
    (hbc : (H.tripleLinkUnion s).Adj b c) : x ≠ y := by
  rintro rfl
  exact hH.tripleLink_no_two_color_triangle s hab hac hbc

section Finite

variable [Fintype V]

/-- The link edge set is exactly the union of the anchor edge sets. -/
theorem tripleLinkUnion_edgeFinset (H : KGraph 3 V) (s : Finset V) :
    (H.tripleLinkUnion s).edgeFinset = s.biUnion (fun x => (H.tripleLink x).edgeFinset) := by
  ext e
  induction e using Sym2.ind with
  | _ a b => simp

theorem tripleLink_anchor_not_mem (H : KGraph 3 V) (x : V)
    {e : Sym2 V} (he : e ∈ (H.tripleLink x).edgeFinset) : x ∉ e.toFinset := by
  induction e using Sym2.ind with
  | _ a b =>
    have h : {x, a, b} ∈ H.edges := by simpa using he
    have hd := Finset.card_triple_eq_three_iff.mp (H.uniform _ h)
    simpa [Sym2.toFinset_mk_eq] using (show x ≠ a ∧ x ≠ b from ⟨hd.1, hd.2.1⟩)

/-- A link edge is sent to the genuine incident triple by inserting its anchor. -/
theorem tripleLink_edgeFinset_image (H : KGraph 3 V) (x : V) :
    (H.tripleLink x).edgeFinset.image (fun e => insert x e.toFinset) =
      H.edges.filter (fun e => x ∈ e) := by
  ext e
  constructor
  · rintro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    induction p using Sym2.ind with
    | _ a b =>
      have h : {x, a, b} ∈ H.edges := by simpa using hp
      simpa [Sym2.toFinset_mk_eq] using h
  · intro he
    obtain ⟨he, hx⟩ := Finset.mem_filter.mp he
    have hc : (e.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem hx, H.uniform e he]
    obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp hc
    have heq : insert x ({a, b} : Finset V) = e := by
      rw [← hab, Finset.insert_erase hx]
    apply Finset.mem_image.mpr
    refine ⟨s(a, b), ?_, ?_⟩
    · have h : {x, a, b} ∈ H.edges := heq.symm ▸ he
      simpa using h
    · simpa only [Sym2.toFinset_mk_eq] using heq

/-- The usual vertex degree equals the actual unordered link edge count. -/
theorem tripleLink_card_eq_incident_card (H : KGraph 3 V) (x : V) :
    (H.tripleLink x).edgeFinset.card = (H.edges.filter (fun e => x ∈ e)).card := by
  rw [← tripleLink_edgeFinset_image]
  symm
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have he : a.toFinset = b.toFinset := by
    have h := congrArg (fun e : Finset V => e.erase x) hab
    simpa only [Finset.erase_insert (H.tripleLink_anchor_not_mem x ha),
      Finset.erase_insert (H.tripleLink_anchor_not_mem x hb)] using h
  apply Sym2.ext
  intro y
  simpa only [← Sym2.mem_toFinset] using iff_of_eq (congrArg (fun e : Finset V => y ∈ e) he)

/-- On any actual pair-covered anchor set, the link union counts disjoint links. -/
theorem Cancellative.tripleLinkUnion_card {H : KGraph 3 V} (hH : H.Cancellative)
    (s : Finset V)
    (hcover : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ z, {x, y, z} ∈ H.edges) :
    (H.tripleLinkUnion s).edgeFinset.card = ∑ x ∈ s, (H.tripleLink x).edgeFinset.card := by
  rw [tripleLinkUnion_edgeFinset, Finset.card_biUnion]
  intro x hx y hy hxy
  obtain ⟨z, hz⟩ := hcover x hx y hy hxy
  exact SimpleGraph.disjoint_edgeFinset.mpr (hH.tripleLink_disjoint_of_covered hz)

/-- The total degrees of a covered set of vertices fit inside one ordinary graph. -/
theorem Cancellative.sum_tripleLink_card_le_choose {H : KGraph 3 V}
    (hH : H.Cancellative) (s : Finset V)
    (hcover : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ z, {x, y, z} ∈ H.edges) :
    (∑ x ∈ s, (H.tripleLink x).edgeFinset.card) ≤ (Fintype.card V).choose 2 := by
  rw [← hH.tripleLinkUnion_card s hcover]
  exact (H.tripleLinkUnion s).card_edgeFinset_le_card_choose_two

end Finite
end SingletonTransfer.KGraph
