module

public import SingletonTransfer.Structure.EditDistance
public import Mathlib.Data.Fintype.Sum

/-!
# Editing restrictions after matching their common vertices

An injective restriction changes only on a globally edited edge or on a
tuple meeting a vertex at which the two restriction maps disagree.  The
second contribution is bounded by the exact binomial incident-edge count.
Equal-size data sets admit a bijection fixing their intersection.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators symmDiff
attribute [local instance] Classical.propDecidable

universe u v
variable {k : ℕ} {V : Type u} {U : Type v}
  [DecidableEq V] [DecidableEq U] [Fintype U]

def incidentSets (k : ℕ) (A : Finset U) : Finset (Finset U) :=
  (Finset.univ.powersetCard k).filter (fun e => ∃ x ∈ e, x ∈ A)

theorem mem_incidentSets (A : Finset U) (e : Finset U) :
    e ∈ incidentSets k A ↔ e.card = k ∧ ∃ x ∈ e, x ∈ A := by
  simp [incidentSets]

theorem card_incidentSets_le (A : Finset U) (hk : 0 < k) :
    (incidentSets k A).card ≤ A.card * (Fintype.card U - 1).choose (k - 1) := by
  let star (x : U) := (Finset.univ.powersetCard k).filter (fun e : Finset U => {x} ⊆ e)
  have hsub : incidentSets k A ⊆ A.biUnion star := by
    intro e he
    obtain ⟨hcard, x, hxe, hxA⟩ := (mem_incidentSets A e).mp he
    apply Finset.mem_biUnion.mpr
    refine ⟨x, hxA, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
      Finset.singleton_subset_iff.mpr hxe⟩
  have hstar (x : U) : (star x).card = (Fintype.card U - 1).choose (k - 1) := by
    simpa only [star, Finset.card_univ, Finset.card_singleton] using
      Finset.card_filter_powersetCard_subset ({x} : Finset U) Finset.univ k
        (Finset.subset_univ _) (by simp only [Finset.card_singleton]; omega)
  calc
    _ ≤ (A.biUnion star).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ A, (star x).card := Finset.card_biUnion_le
    _ = _ := by simp only [hstar, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- Matching the restriction maps outside `A` accounts for every discrepancy
by either a global edge edit or a possible edge incident with `A`. -/
theorem edgeDisagreement_clone_le (G H : KGraph k V) (f g : U → V)
    (hf : Function.Injective f) (A : Finset U) (hfg : ∀ x, x ∉ A → f x = g x)
    (hk : 0 < k) :
    edgeDisagreement (G.clone f) (H.clone g) ≤ edgeDisagreement G H +
      A.card * (Fintype.card U - 1).choose (k - 1) := by
  let T := (G.clone f).edges ∆ (H.clone g).edges
  let good (e : Finset U) : Prop := ∀ x ∈ e, x ∉ A
  have huniform (e : Finset U) (he : e ∈ T) : e.card = k := by
    rcases Finset.mem_symmDiff.mp he with ⟨h, _⟩ | ⟨h, _⟩
    · exact (G.clone f).uniform e h
    · exact (H.clone g).uniform e h
  have himage : (T.filter good).image (fun e => e.image f) ⊆ G.edges ∆ H.edges := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨he, hgood⟩ := Finset.mem_filter.mp he
    have heq : e.image f = e.image g := Finset.image_congr (fun x hx => hfg x (hgood x hx))
    have hcard := huniform e he
    simpa only [T, Finset.mem_symmDiff, mem_clone, hcard, true_and, ← heq] using he
  have hgood : (T.filter good).card ≤ edgeDisagreement G H := by
    calc
      _ = ((T.filter good).image (fun e => e.image f)).card :=
        (Finset.card_image_of_injective _ (Finset.image_injective hf)).symm
      _ ≤ _ := Finset.card_le_card himage
  have hbad : (T.filter (fun e => ¬good e)).card ≤
      A.card * (Fintype.card U - 1).choose (k - 1) := by
    apply (Finset.card_le_card (show T.filter (fun e => ¬good e) ⊆ incidentSets k A from ?_)).trans
      (card_incidentSets_le A hk)
    intro e he
    obtain ⟨he, hbad⟩ := Finset.mem_filter.mp he
    apply (mem_incidentSets A e).mpr
    refine ⟨huniform e he, ?_⟩
    dsimp only [good] at hbad
    push Not at hbad
    exact hbad
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) good
  change T.card ≤ _
  omega

/-- An equal-size data matching can preserve every vertex in the intersection. -/
theorem exists_dataEquiv_fix_intersection (S T : Finset V) (hcard : S.card = T.card) :
    ∃ e : S ≃ T, ∀ x : S, x.val ∈ T → (e x).val = x.val := by
  classical
  let A : Finset S := Finset.univ.filter (fun x : S => x.val ∈ T)
  have hAT : A.image (Subtype.val : S → V) ⊆ T := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hy).2
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq
    (by simpa only [Fintype.card_coe] using hcard : Fintype.card S = T.card)
    hAT (Subtype.val_injective.injOn)
  exact ⟨e, fun x hx => he x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)⟩

theorem card_dataOutside (S T : Finset V) :
    (Finset.univ.filter (fun x : S => x.val ∉ T)).card = (S \ T).card := by
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro x hx
    obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
    exact ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT⟩, rfl⟩

/-- Pulling a graph back along an equivalence agrees with relabelling by its inverse. -/
theorem clone_equiv (G : KGraph k V) (e : U ≃ V) : G.clone e = G.relabel e.symm := by
  apply KGraph.ext
  ext s
  have h : (s.image e).image e.symm = s := by simp [Finset.image_image]
  have hm : s ∈ (G.relabel e.symm).edges ↔ s.image e ∈ G.edges := by
    simpa only [h] using mem_edges_relabel G e.symm (s.image e)
  rw [mem_clone, hm]
  constructor
  · exact And.right
  · intro hs
    refine ⟨?_, hs⟩
    have hc := G.uniform _ hs
    rwa [Finset.card_image_of_injective _ e.injective] at hc

/-- Relabelling an induced graph produces the restriction along the composed
vertex injection; this retains isolated vertices as well. -/
theorem induce_relabel_equiv (H : KGraph k V) (T : Finset V) (e : U ≃ T) :
    (H.induce T).relabel e.symm = H.clone (fun x => (e x).val) := by
  apply KGraph.ext
  ext s
  have h : (s.image e).image e.symm = s := by simp [Finset.image_image]
  have hm : s ∈ ((H.induce T).relabel e.symm).edges ↔ s.image e ∈ (H.induce T).edges := by
    simpa only [h] using mem_edges_relabel (H.induce T) e.symm (s.image e)
  rw [hm, mem_edges_induce, mem_clone]
  have himage : (s.image e).image Subtype.val = s.image (fun x => (e x).val) := by
    rw [Finset.image_image]
    rfl
  rw [himage]
  constructor
  · intro hs
    refine ⟨?_, hs⟩
    have hc := H.uniform _ hs
    have hi : Function.Injective (fun x : U => (e x).val) :=
      fun a b hab => e.injective (Subtype.ext hab)
    rwa [Finset.card_image_of_injective _ hi] at hc
  · exact And.right

/-- Equal-size data sets can be compared after fixing their intersection.
This is the precise finite restriction estimate used by the reverse join
edit inequality. -/
theorem exists_induce_edit_bound (G H : KGraph k V) (S T : Finset V)
    (hcard : S.card = T.card) (hk : 0 < k) :
    ∃ e : S ≃ T,
      (∀ x : S, x.val ∈ T → (e x).val = x.val) ∧
      edgeDisagreement (G.induce S) ((H.induce T).relabel e.symm) ≤
        edgeDisagreement G H + (S \ T).card * (S.card - 1).choose (k - 1) := by
  obtain ⟨e, he⟩ := exists_dataEquiv_fix_intersection S T hcard
  refine ⟨e, he, ?_⟩
  rw [induce_relabel_equiv]
  have h := edgeDisagreement_clone_le G H (Subtype.val : S → V)
    (fun x => (e x).val) Subtype.val_injective
    (Finset.univ.filter (fun x : S => x.val ∉ T))
    (fun x hx => (he x (by simpa using hx)).symm) hk
  simpa only [induce, card_dataOutside, Fintype.card_coe] using h

omit [DecidableEq U] in
/-- The normalized cost of all possible edges through one vertex is at
most `k / |U|`, including the cases with fewer than `k` vertices. -/
theorem editScale_mul_choose_le [Nonempty U] (hk : 0 < k) :
    editScale k U * ((Fintype.card U - 1).choose (k - 1) : ℝ) ≤
      (k : ℝ) / Fintype.card U := by
  have hnat : k.factorial * (Fintype.card U - 1).choose (k - 1) ≤
      k * Fintype.card U ^ (k - 1) := by
    rw [← Nat.mul_factorial_pred (Nat.ne_of_gt hk), Nat.mul_assoc,
      ← Nat.descFactorial_eq_factorial_mul_choose]
    apply Nat.mul_le_mul_left
    apply (Nat.descFactorial_le_pow _ _).trans
    exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have hcast : (k.factorial : ℝ) * (Fintype.card U - 1).choose (k - 1) ≤
      (k : ℝ) * (Fintype.card U : ℝ) ^ (k - 1) := by exact_mod_cast hnat
  have hU : (Fintype.card U : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hpow : (Fintype.card U : ℝ) ^ k =
      (Fintype.card U : ℝ) ^ (k - 1) * Fintype.card U := by
    rw [← pow_succ]
    congr 1
    omega
  unfold editScale
  calc
    _ = ((k.factorial : ℝ) * (Fintype.card U - 1).choose (k - 1)) /
        (Fintype.card U : ℝ) ^ k := by ring
    _ ≤ ((k : ℝ) * (Fintype.card U : ℝ) ^ (k - 1)) /
        (Fintype.card U : ℝ) ^ k := div_le_div_of_nonneg_right hcast (by positivity)
    _ = _ := by rw [hpow]; field_simp

theorem labeledEditDistance_clone_le [Fintype V] [Nonempty V] [Nonempty U]
    (G H : KGraph k V) (f g : U → V) (hf : Function.Injective f)
    (A : Finset U) (hfg : ∀ x, x ∉ A → f x = g x) (hk : 0 < k) :
    labeledEditDistance (G.clone f) (H.clone g) ≤
      ((Fintype.card V : ℝ) / Fintype.card U) ^ k * labeledEditDistance G H +
        (k : ℝ) / Fintype.card U * A.card := by
  have hcount : (edgeDisagreement (G.clone f) (H.clone g) : ℝ) ≤
      edgeDisagreement G H + (A.card : ℝ) * (Fintype.card U - 1).choose (k - 1) := by
    exact_mod_cast edgeDisagreement_clone_le G H f g hf A hfg hk
  have hV : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hU : (Fintype.card U : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hscale : editScale k U =
      ((Fintype.card V : ℝ) / Fintype.card U) ^ k * editScale k V := by
    unfold editScale
    rw [div_pow]
    field_simp
  calc
    _ ≤ editScale k U * (edgeDisagreement G H +
        (A.card : ℝ) * (Fintype.card U - 1).choose (k - 1)) :=
      mul_le_mul_of_nonneg_left hcount editScale_nonneg
    _ = ((Fintype.card V : ℝ) / Fintype.card U) ^ k * labeledEditDistance G H +
        (editScale k U * (Fintype.card U - 1).choose (k - 1)) * A.card := by
      rw [mul_add, hscale, labeledEditDistance]
      ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (editScale_mul_choose_le (U := U) hk) (Nat.cast_nonneg _))

/-- An injective map identifies its domain with its finite image. -/
def finiteImageEquiv (f : U → V) (hf : Function.Injective f) :
    U ≃ Finset.univ.image f :=
  Equiv.ofBijective (fun x => ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), fun y => by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.property
      exact ⟨x, Subtype.ext hx⟩⟩

omit [DecidableEq U] in
@[simp] theorem finiteImageEquiv_apply_val (f : U → V) (hf : Function.Injective f) (x : U) :
    (finiteImageEquiv f hf x).val = f x := rfl

omit [DecidableEq U] in
/-- Two equally large embedded vertex sets admit a matching that fixes
every ambient vertex in their intersection. -/
theorem exists_equiv_match_intersection (f g : U → V)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ e : Equiv.Perm U, ∀ x, f x ∈ Finset.univ.image g → g (e x) = f x := by
  have hcard : (Finset.univ.image f).card = (Finset.univ.image g).card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hg]
  obtain ⟨eST, heST⟩ := exists_dataEquiv_fix_intersection
    (Finset.univ.image f) (Finset.univ.image g) hcard
  let e := (finiteImageEquiv f hf).trans (eST.trans (finiteImageEquiv g hg).symm)
  refine ⟨e, ?_⟩
  intro x hx
  calc
    g (e x) = (eST (finiteImageEquiv f hf x)).val :=
      congrArg Subtype.val ((finiteImageEquiv g hg).apply_symm_apply _)
    _ = f x := heST _ hx

omit [DecidableEq U] in
theorem card_outside_image (f g : U → V) (hf : Function.Injective f) :
    (Finset.univ.filter (fun x => f x ∉ Finset.univ.image g)).card =
      (Finset.univ.image f \ Finset.univ.image g).card := by
  apply Finset.card_bij (fun x _ => f x)
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
      (Finset.mem_filter.mp hx).2⟩
  · exact fun x _ y _ hxy => hf hxy
  · intro y hy
    obtain ⟨hyf, hyg⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hyf
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyg⟩, rfl⟩

end SingletonTransfer.KGraph
