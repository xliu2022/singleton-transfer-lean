module

public import SingletonTransfer.Constructions.DirectedJoin
public import SingletonTransfer.Transforms.PsiJoinRounding

/-! Minimum completion degrees of actual directed joins, for all three ordered positions. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.DirectedJoin

open Palette TestSystem Finset

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

theorem data_completion_subset (P : Palette 3 V) {q t : ℕ} (f : Fin 3)
    (x : OtherPositions f → V) (hx : Function.Injective x) :
    (P.completionSet f x).disjSum (univ : Finset (Fin q × Fin t)) ⊆
      (relation P q t).completionSet f (Sum.inl ∘ x) := by
  intro v hv
  apply (mem_completionSet _ _ _ _).mpr
  cases v with
  | inl v =>
    have hv' : v ∈ P.completionSet f x := by simpa using hv
    rw [← completeTuple_comp,mem_data]
    exact (mem_completionSet _ _ _ _).mp hv'
  | inr v =>
    apply mem_of_mixed P
    · exact Palette.completeTuple_injective f (Sum.inl_injective.comp hx) (fun _ => Sum.inr_ne_inl)
    · rintro ⟨a,ha⟩
      have hf := ha f
      have hcard : 0 < Fintype.card (OtherPositions f) := by rw [card_otherPositions]; decide
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp hcard
      have hi := ha i.val
      simp only [completeTuple_free,color] at hf
      simp only [completeTuple_other,Function.comp_def,color] at hi
      have hbad := hf.trans hi.symm
      cases hbad

theorem same_completion_subset (P : Palette 3 V) {q t : ℕ} (f : Fin 3)
    (x : OtherPositions f → Vertex V q t) (hx : Function.Injective x)
    (a : Fin q) (ha : ∀ i, color (x i) = some a) :
    univ \ rootClass a ⊆ (relation P q t).completionSet f x := by
  intro v hv
  have hv' : color v ≠ some a := fun he => (mem_sdiff.mp hv).2 ((mem_rootClass a v).mpr he)
  apply (mem_completionSet _ _ _ _).mpr
  apply mem_of_mixed P
  · exact Palette.completeTuple_injective f hx (fun i he => hv' ((congrArg color he).trans (ha i)))
  · rintro ⟨b,hb⟩
    have hf := hb f
    have hcard : 0 < Fintype.card (OtherPositions f) := by rw [card_otherPositions]; decide
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hcard
    have hi := hb i.val
    simp only [completeTuple_free] at hf
    simp only [completeTuple_other,ha i] at hi
    exact hv' (hf.trans hi.symm)

theorem mixed_completion_subset (P : Palette 3 V) {q t : ℕ} (f : Fin 3)
    (x : OtherPositions f → Vertex V q t) (hx : Function.Injective x)
    (hc : ¬ ∃ a, ∀ i, color (x i) = a) :
    univ \ univ.image x ⊆ (relation P q t).completionSet f x := by
  intro v hv
  apply (mem_completionSet _ _ _ _).mpr
  apply mem_of_mixed P
  · apply Palette.completeTuple_injective f hx
    intro i he
    exact (mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨i,mem_univ _,he.symm⟩)
  · rintro ⟨a,ha⟩
    apply hc
    exact ⟨a,fun i => by simpa only [completeTuple_other] using ha i.val⟩

theorem hasMinCodegree (P : Palette 3 V) (q t : ℕ) {d b : ℝ}
    (hP : P.HasMinCodegree d)
    (hdata : b ≤ d+(q : ℝ)*t)
    (hsame : b ≤ (Fintype.card V : ℝ)+(q : ℝ)*t-t)
    (hdiff : b ≤ (Fintype.card V : ℝ)+(q : ℝ)*t-2) :
    (relation P q t).HasMinCodegree b := by
  intro f x hx
  by_cases hc : ∃ a, ∀ i, color (x i) = a
  · obtain ⟨a,ha⟩ := hc
    cases a with
    | none =>
      have hl : ∀ i, ∃ v : V, x i = Sum.inl v := by
        intro i
        cases he : x i with
        | inl v => exact ⟨v,rfl⟩
        | inr p => have hh := ha i; simp [he,color] at hh
      choose y hy using hl
      have he : x = Sum.inl ∘ y := funext hy
      have hyinj : Function.Injective y := by
        intro i j hij
        apply hx
        rw [hy i,hy j,hij]
      have hcard := card_le_card (data_completion_subset P (q := q) (t := t) f y hyinj)
      rw [card_disjSum,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hcard
      have hcardR := (Nat.cast_le (α := ℝ)).mpr hcard
      rw [Nat.cast_add,Nat.cast_mul] at hcardR
      rw [he]
      linarith only [hcardR,hP f y hyinj,hdata]
    | some a =>
      have hsub := card_le_card (same_completion_subset P f x hx a ha)
      have hdel := card_le_card_sdiff_add_card
        (s := (univ : Finset (Vertex V q t))) (t := rootClass a)
      rw [card_univ,vertex_card,card_rootClass] at hdel
      have hbound : Fintype.card V+q*t ≤ ((relation P q t).completionSet f x).card+t := by omega
      have hboundR := (Nat.cast_le (α := ℝ)).mpr hbound
      simp only [Nat.cast_add,Nat.cast_mul] at hboundR
      linarith only [hboundR,hsame]
  · have hsub := card_le_card (mixed_completion_subset P f x hx hc)
    have hdel := card_le_card_sdiff_add_card
      (s := (univ : Finset (Vertex V q t))) (t := univ.image x)
    have himage : (univ.image x).card ≤ 2 := by
      simpa only [card_univ,card_otherPositions] using card_image_le (s := univ) (f := x)
    rw [card_univ,vertex_card] at hdel
    have hbound : Fintype.card V+q*t ≤ ((relation P q t).completionSet f x).card+2 := by omega
    have hboundR := (Nat.cast_le (α := ℝ)).mpr hbound
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hboundR
    linarith only [hboundR,hdiff]

theorem hasMinCodegree_rounded (P : Palette 3 V) (q t : ℕ) {a : ℝ}
    (ha : a ≤ 1) (hP : P.HasMinCodegree (a*Fintype.card V))
    (ht_upper : (t : ℝ) ≤ (1-a)*Fintype.card V)
    (ht_lower : (1-a)*Fintype.card V-1 ≤ (t : ℝ)) :
    (relation P q t).HasMinCodegree
      (psi q a*Fintype.card (Vertex V q t)-2) := by
  have hround := psi_join_deficit_bounds q (Fintype.card V) t ha ht_upper ht_lower
  rw [vertex_card,Nat.cast_add,Nat.cast_mul]
  apply hasMinCodegree P q t hP
  · nlinarith only [hround.1]
  · nlinarith only [hround.2]
  · have hmass : (0 : ℝ) ≤ (Fintype.card V : ℝ)+(q : ℝ)*t := by positivity
    have hle := mul_le_mul_of_nonneg_right (psi_le_one q ha) hmass
    simpa only [one_mul] using sub_le_sub_right hle 2

theorem hasMinCodegree_floor (P : Palette 3 V) (q : ℕ) {a : ℝ}
    (ha : a ≤ 1) (hP : P.HasMinCodegree (a*Fintype.card V)) :
    (relation P q ⌊(1-a)*Fintype.card V⌋₊).HasMinCodegree
      (psi q a*Fintype.card (Vertex V q ⌊(1-a)*Fintype.card V⌋₊)-2) := by
  apply hasMinCodegree_rounded P q _ ha hP
  · exact Nat.floor_le (mul_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg _))
  · exact (Nat.sub_one_lt_floor _).le

end SingletonTransfer.DirectedJoin
