module

public import SingletonTransfer.Palette.RootAnchorSystems
public import SingletonTransfer.Palette.AnchoredRootLabelling
public import Mathlib.Data.Finset.Prod

/-! Sharp color counts for root anchors. A cooccurrence whose two endpoints
are already present costs only one extra color. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette
open scoped BigOperators
open Finset
universe u v w
variable {q : ℕ} {V : Type u} {ι : Type v} {W : ι → Type w}
attribute [local instance] Classical.propDecidable

theorem Cooccurs.exists_single_completion {P : Palette 3 V} {x y : V}
    (h : P.Cooccurs x y) : ∃ z : V, CooccursOn P {x,y,z} x y := by
  classical
  obtain ⟨t,ht,i,j,hij,hi,hj⟩ := h
  have hex : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> simp_all <;> decide
  obtain ⟨k,hki,hkj⟩ := hex
  refine ⟨t k,t,ht,?_,i,j,hij,hi,hj⟩
  intro a
  have ha : a=i ∨ a=j ∨ a=k := by omega
  rcases ha with rfl | rfl | rfl <;> simp [hi,hj]

theorem exists_root_anchor_system_exact (A : ∀ i, Palette 3 (W i)) (Q : Palette 3 V)
    (a : Fin q → V) {p : ℕ}
    (hpin : ∀ i, ∃ S : Finset V, S.card ≤ p ∧ a i ∈ S ∧ RootForcedOn A q Q S (a i))
    (hcross : ∀ i j, i ≠ j → Q.Cooccurs (a i) (a j)) :
    ∃ R : RootAnchorSystem A Q q, R.anchor=a ∧ R.base.card ≤ q*p+q.choose 2 := by
  classical
  choose U hUc hUm hUf using hpin
  let pairs := ((univ : Finset (Fin q)) ×ˢ univ).filter fun ij => ij.1 < ij.2
  have hpairs : pairs.card=q.choose 2 := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      (Finset.card_product_filter_lt (s := (univ : Finset (Fin q))))
  have hex (ij : pairs) : ∃ z : V,
      CooccursOn Q {a ij.val.1,a ij.val.2,z} (a ij.val.1) (a ij.val.2) :=
    (hcross ij.val.1 ij.val.2 (ne_of_lt (mem_filter.mp ij.property).2)).exists_single_completion
  choose c hc using hex
  let extra := (univ : Finset pairs).image c
  let B := (univ.biUnion U) ∪ extra
  have hUB (i : Fin q) : U i ⊆ B := by
    intro x hx
    exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)
  have hAB (i : Fin q) : a i ∈ B := hUB i (hUm i)
  have hpair (i j : Fin q) (hij : i<j) : CooccursOn Q B (a i) (a j) := by
    let ij : pairs := ⟨(i,j),by simp only [pairs,mem_filter,mem_product,mem_univ,true_and]; exact hij⟩
    apply (hc ij).mono
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hAB i
    · exact hAB j
    · exact mem_union_right _ (Finset.mem_image.mpr ⟨ij,mem_univ _,rfl⟩)
  let R : RootAnchorSystem A Q q := {
    base := B
    anchor := a
    mem := hAB
    forced := fun i => (hUf i).mono (hUB i)
    cross := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hij | hji
      · exact hpair i j hij
      · exact (hpair j i hji).symm }
  refine ⟨R,rfl,?_⟩
  have hU : (univ.biUnion U).card ≤ q*p := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i : Fin q, p := sum_le_sum fun i _ => hUc i
      _ = _ := by simp
  have hE : extra.card ≤ q.choose 2 := by
    exact card_image_le.trans_eq (by simp only [card_univ,Fintype.card_coe,hpairs])
  exact (card_union_le _ _).trans (Nat.add_le_add hU hE)

theorem RootAnchorSystem.exists_direct_witness_exact
    {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V} (R : RootAnchorSystem A Q q)
    {x : V} {i : Fin q} {p : ℕ}
    (hpin : ∃ U : Finset V, U.card ≤ p ∧ x ∈ U ∧ RootForcedOn A q Q U x)
    (hcross : ∀ j, j ≠ i → Q.Cooccurs x (R.anchor j)) :
    ∃ S : Finset V, S.card ≤ p+(q-1) ∧ x ∈ S ∧ R.Fixes S x (some i) := by
  classical
  obtain ⟨U,hUc,hUm,hUf⟩ := hpin
  have hex (j : Fin q) : ∃ z : V,
      j ≠ i → CooccursOn Q {x,R.anchor j,z} x (R.anchor j) := by
    by_cases hji : j=i
    · exact ⟨x,fun h => (h hji).elim⟩
    · obtain ⟨z,hz⟩ := (hcross j hji).exists_single_completion
      exact ⟨z,fun _ => hz⟩
  choose c hc using hex
  let E := (univ.erase i).image c
  let S := U ∪ E
  have hUS : U ⊆ S := subset_union_left
  have hx : x ∈ S := hUS hUm
  have hE : E.card ≤ q-1 := card_image_le.trans_eq (by simp)
  refine ⟨S,(card_union_le _ _).trans (Nat.add_le_add hUc hE),hx,?_⟩
  intro ρ hρ
  obtain ⟨r,hr,ha⟩ := root_anchor_labels_bijective A Q R.base R.anchor
    R.forced R.cross (hρ.mono subset_union_left)
  apply label_eq_anchor_of_excluding_other_anchors hρ R.anchor r hr.2 ha
    (hUf ρ (hρ.mono (hUS.trans subset_union_right)))
  intro j hji
  apply (hc j hji).mono
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact mem_union_right _ hx
  · exact mem_union_left _ (R.mem j)
  · exact mem_union_right _ (mem_union_right _
      (Finset.mem_image.mpr ⟨j,mem_erase.mpr ⟨hji,mem_univ _⟩,rfl⟩))

end SingletonTransfer.Palette
