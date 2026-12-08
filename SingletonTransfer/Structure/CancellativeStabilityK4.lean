module

public import SingletonTransfer.Structure.CancellativeStabilityLinks
public import Mathlib.Data.Nat.Choose.Cast

/-!
# A high-degree cancellative link union is K₄-free

A four-clique in the three-colored union sees every color at every vertex.
Together with the three anchor vertices it therefore gives seven vertices
whose pairs are all covered by actual triples. Their disjoint links would
have too many ordinary edges. The conclusion is obtained from the real
link cardinalities, without a forbidden-pattern or stability assumption.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} [DecidableEq V]

/-- Each vertex of a four-clique is incident to an edge of every anchor color. -/
theorem Cancellative.fourClique_incident_color {H : KGraph 3 V} (hH : H.Cancellative)
    (e s : Finset V) (he : e.card = 3)
    (hs : (H.tripleLinkUnion e).IsNClique 4 s)
    {p x : V} (hp : p ∈ s) (hx : x ∈ e) :
    ∃ q ∈ s, (H.tripleLink x).Adj p q := by
  have hw (q : ↥(s.erase p)) : ∃ a : ↥e, (H.tripleLink a).Adj p q := by
    have hq := Finset.mem_erase.mp q.property
    obtain ⟨a, ha, hadj⟩ := hs.isClique hp hq.2 hq.1.symm
    exact ⟨⟨a, ha⟩, hadj⟩
  let color : ↥(s.erase p) → ↥e := fun q => Classical.choose (hw q)
  have hcolor (q : ↥(s.erase p)) : (H.tripleLink (color q)).Adj p q :=
    Classical.choose_spec (hw q)
  have hinj : Function.Injective color := by
    intro a b hab
    by_contra hne
    have hab' : (a : V) ≠ b := fun h => hne (Subtype.ext h)
    have hclose := hs.isClique (Finset.mem_erase.mp a.property).2
      (Finset.mem_erase.mp b.property).2 hab'
    exact hH.tripleLink_triangle_colors_ne e (hcolor a) (hcolor b) hclose
      (congrArg Subtype.val hab)
  have hcard : Fintype.card ↥(s.erase p) = Fintype.card ↥e := by
    simp only [Fintype.card_coe]
    rw [Finset.card_erase_of_mem hp, hs.card_eq, he]
  have hsurj := ((Fintype.bijective_iff_injective_and_card color).mpr ⟨hinj, hcard⟩).2
  obtain ⟨q, hq⟩ := hsurj ⟨x, hx⟩
  refine ⟨q, (Finset.mem_erase.mp q.property).2, ?_⟩
  simpa only [hq] using hcolor q

/-- Such a four-clique is disjoint from the actual three anchor vertices. -/
theorem Cancellative.fourClique_disjoint_anchors {H : KGraph 3 V}
    (hH : H.Cancellative) (e s : Finset V) (he : e.card = 3)
    (hs : (H.tripleLinkUnion e).IsNClique 4 s) : Disjoint e s := by
  apply Finset.disjoint_left.mpr
  intro x hx hsx
  obtain ⟨q, _, hq⟩ := hH.fourClique_incident_color e s he hs hsx hx
  exact H.tripleLink_not_adj_anchor x q hq

/-- Any two distinct points of an actual triple have an actual third completion. -/
theorem exists_completion_of_mem_three_edge (H : KGraph 3 V) {e : Finset V}
    (he : e ∈ H.edges) {x y : V} (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) :
    ∃ z, {x, y, z} ∈ H.edges := by
  have hp : ({x, y} : Finset V) ⊆ e := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hc : (e \ {x, y}).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hp
    rw [Finset.card_pair hxy, H.uniform e he] at h
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
  have heq : e = {x, y, z} := by
    calc
      e = (e \ {x, y}) ∪ {x, y} := (Finset.sdiff_union_of_subset hp).symm
      _ = {x, y, z} := by rw [hz]; ext a; simp; tauto
  exact ⟨z, heq ▸ he⟩

/-- The seven vertices supplied by a four-clique have all pairs covered in H. -/
theorem Cancellative.fourClique_union_pairCovered {H : KGraph 3 V}
    (hH : H.Cancellative) (e s : Finset V) (he : e ∈ H.edges)
    (hs : (H.tripleLinkUnion e).IsNClique 4 s) :
    ∀ x ∈ e ∪ s, ∀ y ∈ e ∪ s, x ≠ y → ∃ z, {x, y, z} ∈ H.edges := by
  intro x hx y hy hxy
  rcases Finset.mem_union.mp hx with hx | hx <;>
    rcases Finset.mem_union.mp hy with hy | hy
  · exact H.exists_completion_of_mem_three_edge he hx hy hxy
  · exact hH.fourClique_incident_color e s (H.uniform e he) hs hy hx
      |>.imp fun z hz => hz.2
  · obtain ⟨z, _, hz⟩ := hH.fourClique_incident_color e s (H.uniform e he) hs hx hy
    exact ⟨z, by simpa only [tripleLink_adj, Finset.insert_comm] using hz⟩
  · obtain ⟨z, _, hz⟩ := hs.isClique hx hy hxy
    exact ⟨z, (triple_mem_rotate H z x y).mp hz⟩

/-- A quantitative finite K₄ exclusion. The threshold `n²/14` is lower than
the asymptotic cancellative extremal vertex degree `n²/9`. -/
theorem Cancellative.tripleLinkUnion_cliqueFree_four {H : KGraph 3 V}
    [Fintype V]
    (hH : H.Cancellative) (e : Finset V) (he : e ∈ H.edges)
    (hdeg : ∀ x : V, (Fintype.card V : ℝ) ^ 2 / 14 <
      ((H.tripleLink x).edgeFinset.card : ℝ)) :
    (H.tripleLinkUnion e).CliqueFree 4 := by
  intro s hs
  have hdis := hH.fourClique_disjoint_anchors e s (H.uniform e he) hs
  have hcard : (e ∪ s).card = 7 := by
    rw [Finset.card_union_of_disjoint hdis, H.uniform e he, hs.card_eq]
  have hcover := hH.fourClique_union_pairCovered e s he hs
  have hb := hH.sum_tripleLink_card_le_choose (e ∪ s) hcover
  have hsum : (Fintype.card V : ℝ) ^ 2 / 2 <
      ∑ x ∈ e ∪ s, ((H.tripleLink x).edgeFinset.card : ℝ) := by
    have hne : (e ∪ s).Nonempty := Finset.card_pos.mp (by omega)
    have h := Finset.sum_lt_sum_of_nonempty hne (fun x _ => hdeg x)
    simp only [Finset.sum_const, hcard, nsmul_eq_mul] at h
    norm_num at h
    linarith
  have hb' : (∑ x ∈ e ∪ s, ((H.tripleLink x).edgeFinset.card : ℝ)) ≤
      ((Fintype.card V).choose 2 : ℝ) := by exact_mod_cast hb
  have hc : ((Fintype.card V).choose 2 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    nlinarith [show (0 : ℝ) ≤ Fintype.card V by positivity]
  exact (not_lt_of_ge (hb'.trans hc)) hsum

end SingletonTransfer.KGraph
