module

public import SingletonTransfer.Density.CofaceLinkSampling
public import SingletonTransfer.Density.FaceInfluence

/-!
# Only linearly many face colors affect a prescribed link

With the base face color fixed, every other face color affects at most
one vertex of the link. All possible influential faces occur among the
other faces of a one-vertex extension. Their number is at most
`(k-1) * |V|`, giving the concentration scale needed for vertex–pair
density rather than the much larger ambient face count.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators
open ReducedGraph

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [LinearOrder V]

def otherExtensionFaces (hk : 0 < k) (b : Face (k - 1) V) (v : V)
    (hv : v ∉ b.val) : Finset (Face (k - 1) V) :=
  (Finset.univ.erase (extensionPosition hk b v hv)).image
    (faceTuple (extensionFace hk b v hv).val (extensionFace hk b v hv).property)

omit [Fintype V] in
theorem mem_otherExtensionFaces (hk : 0 < k) (b : Face (k - 1) V) (v : V)
    (hv : v ∉ b.val) (q : Face (k - 1) V) :
    q ∈ otherExtensionFaces hk b v hv ↔ q.val ⊆ insert v b.val ∧ q ≠ b := by
  constructor
  · intro hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨faceTuple_subset _ _ _, ?_⟩
    intro he
    have hi' := (Finset.mem_erase.mp hi).1
    apply hi'
    apply faceTuple_injective (extensionFace hk b v hv).val (extensionFace hk b v hv).property
    exact he.trans (faceTuple_extensionPosition hk b v hv).symm
  · rintro ⟨hqb, hne⟩
    obtain ⟨i, hi⟩ := faceTuple_surjective (extensionFace hk b v hv).val
      (extensionFace hk b v hv).property hk q hqb
    refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hi⟩
    intro he
    subst i
    exact hne (hi.symm.trans (faceTuple_extensionPosition hk b v hv))

omit [Fintype V] in
theorem card_otherExtensionFaces (hk : 0 < k) (b : Face (k - 1) V) (v : V)
    (hv : v ∉ b.val) : (otherExtensionFaces hk b v hv).card = k - 1 := by
  rw [otherExtensionFaces, Finset.card_image_of_injective _ (faceTuple_injective _ _)]
  simp

def cofaceInfluenceFaces (hk : 0 < k) (b : Face (k - 1) V) : Finset (Face (k - 1) V) :=
  Finset.univ.biUnion (fun v => if hv : v ∉ b.val then otherExtensionFaces hk b v hv else ∅)

theorem mem_cofaceInfluenceFaces (hk : 0 < k) (b q : Face (k - 1) V) :
    q ∈ cofaceInfluenceFaces hk b ↔
      ∃ v : V, v ∉ b.val ∧ q.val ⊆ insert v b.val ∧ q ≠ b := by
  simp only [cofaceInfluenceFaces, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv⟩
    by_cases hvb : v ∉ b.val
    · simp only [dite_eq_left hvb] at hv
      exact ⟨v, hvb, (mem_otherExtensionFaces hk b v hvb q).mp hv⟩
    · simp only [dite_eq_right hvb, Finset.notMem_empty] at hv
  · rintro ⟨v, hv, hq⟩
    exact ⟨v, by simpa only [dite_eq_left hv] using (mem_otherExtensionFaces hk b v hv q).mpr hq⟩

theorem card_cofaceInfluenceFaces_le (hk : 0 < k) (b : Face (k - 1) V) :
    (cofaceInfluenceFaces hk b).card ≤ (k - 1) * Fintype.card V := by
  unfold cofaceInfluenceFaces
  calc
    _ ≤ ∑ v : V, (if hv : v ∉ b.val then otherExtensionFaces hk b v hv else ∅).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _v : V, (k - 1) := by
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : v ∉ b.val
      · simp only [dite_eq_left hv, card_otherExtensionFaces, le_refl]
      · simp only [dite_eq_right hv, Finset.card_empty, Nat.zero_le]
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype V] in
theorem coface_other_has_extra_vertex {b q : Face (k - 1) V} (hqb : q ≠ b) :
    ∃ z : V, z ∈ q.val ∧ z ∉ b.val := by
  by_contra hn
  push Not at hn
  apply hqb
  apply Subtype.ext
  exact Finset.eq_of_subset_of_card_le hn (by rw [b.property, q.property])

end SingletonTransfer.KGraph

namespace SingletonTransfer.Palette

open scoped BigOperators
open ReducedGraph

universe u v
variable {k : ℕ} {V : Type u} {C : Type v}
  [Fintype V] [LinearOrder V] [DecidableEq C]

theorem cofaceLink_update_eq_of_not_influential (P : Palette k C) (hk : 0 < k)
    (χ : Face (k - 1) V → C) (b q : Face (k - 1) V) (A : Finset V) (a : C)
    (hqb : q ≠ b) (hq : q ∉ KGraph.cofaceInfluenceFaces hk b) :
    (P.graphOfFaceColours (Function.update χ q a)).cofaceLink b A =
      (P.graphOfFaceColours χ).cofaceLink b A := by
  ext v
  simp only [KGraph.cofaceLink, Finset.mem_filter, Finset.mem_sdiff]
  by_cases hv : v ∈ A ∧ v ∉ b.val
  · have hsubset : ¬ q.val ⊆ insert v b.val := by
      intro hs
      exact hq ((KGraph.mem_cofaceInfluenceFaces hk b q).mpr ⟨v, hv.2, hs, hqb⟩)
    have hsame := faceColours_update_edge_iff P χ q a (insert v b.val)
      (extensionFace hk b v hv.2).property hsubset
    exact and_congr_right (fun _ => hsame)
  · simp only [hv, false_and]

theorem cofaceLink_update_card_abs_le_one (P : Palette k C) (hk : 0 < k)
    (χ : Face (k - 1) V → C) (b q : Face (k - 1) V) (A : Finset V) (a : C)
    (hqb : q ≠ b) :
    |(((P.graphOfFaceColours χ).cofaceLink b A).card : ℝ) -
      ((P.graphOfFaceColours (Function.update χ q a)).cofaceLink b A).card| ≤ 1 := by
  obtain ⟨z, hzq, hzb⟩ := KGraph.coface_other_has_extra_vertex hqb
  have hpoint (v : V) (hv : v ∈ A \ b.val) :
      |(if insert v b.val ∈ (P.graphOfFaceColours χ).edges then (1 : ℝ) else 0) -
        (if insert v b.val ∈ (P.graphOfFaceColours (Function.update χ q a)).edges
          then 1 else 0)| ≤ if v = z then 1 else 0 := by
    by_cases hvz : v = z
    · simp only [hvz, ↓reduceIte]
      split_ifs <;> norm_num
    · have hsubset : ¬ q.val ⊆ insert v b.val := by
        intro hs
        rcases Finset.mem_insert.mp (hs hzq) with he | hb
        · exact hvz he.symm
        · exact hzb hb
      have hsame := faceColours_update_edge_iff P χ q a (insert v b.val)
        (extensionFace hk b v (Finset.mem_sdiff.mp hv).2).property hsubset
      simp only [hsame, sub_self, abs_zero, hvz, ↓reduceIte, le_refl]
  have hcount (ψ : Face (k - 1) V → C) :
      (((P.graphOfFaceColours ψ).cofaceLink b A).card : ℝ) =
        ∑ v ∈ A \ b.val,
          if insert v b.val ∈ (P.graphOfFaceColours ψ).edges then (1 : ℝ) else 0 := by
    simp only [KGraph.cofaceLink, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  rw [hcount, hcount, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ A \ b.val,
        |(if insert v b.val ∈ (P.graphOfFaceColours χ).edges then (1 : ℝ) else 0) -
          (if insert v b.val ∈ (P.graphOfFaceColours (Function.update χ q a)).edges
            then 1 else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ A \ b.val, if v = z then (1 : ℝ) else 0 := Finset.sum_le_sum hpoint
    _ ≤ 1 := by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num

/-- After fixing the base color, every influential coordinate changes
the link by at most one and every other coordinate has zero influence. -/
theorem fixed_cofaceLink_bounded_difference (P : Palette k C) (hk : 0 < k)
    (χ : Face (k - 1) V → C) (b q : Face (k - 1) V) (A : Finset V) (a c : C) :
    |(((P.graphOfFaceColours (Function.update χ b c)).cofaceLink b A).card : ℝ) -
      ((P.graphOfFaceColours (Function.update (Function.update χ q a) b c)).cofaceLink b A).card| ≤
        if q ∈ KGraph.cofaceInfluenceFaces hk b then 1 else 0 := by
  by_cases hqb : q = b
  · subst q
    simp only [Function.update_idem, sub_self, abs_zero]
    split_ifs <;> norm_num
  · rw [Function.update_comm hqb]
    by_cases hq : q ∈ KGraph.cofaceInfluenceFaces hk b
    · simpa only [hq, ↓reduceIte] using
        cofaceLink_update_card_abs_le_one P hk (Function.update χ b c) b q A a hqb
    · rw [cofaceLink_update_eq_of_not_influential P hk _ b q A a hqb hq]
      simp only [sub_self, abs_zero, hq, ↓reduceIte, le_refl]

end SingletonTransfer.Palette
