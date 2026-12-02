module

public import SingletonTransfer.Regularity.LabelEditBounds

/-!
# Actual errors of fibre-dependent decoding

A decoder may depend on the actual lower profile. Summing its error over
the disjoint profile fibres loses no factor for the number of profiles.
Composing two approximations adds their errors and, when the lower profile
has changed, the actual profile-change error. All bounds count actual
points and also apply inside a prescribed ambient set.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v w z t l

attribute [local instance] Classical.propDecidable

variable {X : Type u} [Fintype X]

/-- A fibre-dependent decoding error is counted once in the actual base fibre. -/
theorem sum_fiber_decoding_error_card
    {B : Type v} [Fintype B] {C : Type w} {D : Type z}
    (b : X → B) (f : X → C) (g : X → D) (decode : B → D → C) :
    (∑ p, ((labelCell b p).filter (fun x => f x ≠ decode p (g x))).card) =
      (changedLabels f (fun x => decode (b x) (g x))).card := by
  classical
  have hcell (p : B) :
      (labelCell b p).filter (fun x => f x ≠ decode p (g x)) =
        (changedLabels f (fun x => decode (b x) (g x))).filter (fun x => b x = p) := by
    ext x
    simp only [Finset.mem_filter, mem_labelCell, mem_changedLabels]
    constructor
    · rintro ⟨hp, hneq⟩
      exact ⟨by simpa only [hp] using hneq, hp⟩
    · rintro ⟨hneq, hp⟩
      exact ⟨hp, by simpa only [hp] using hneq⟩
  simp_rw [hcell]
  simpa only [Finset.mem_univ, Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter
      (changedLabels f (fun x => decode (b x) (g x))) Finset.univ b

/-- Per-fibre relative errors give the same global error, with no profile-count loss. -/
theorem decoded_label_edit_bound_of_fiber_bounds
    {B : Type v} [Fintype B] {C : Type w} {D : Type z}
    (b : X → B) (f : X → C) (g : X → D) (decode : B → D → C) {ν : ℝ}
    (herror : ∀ p, (((labelCell b p).filter
      (fun x => f x ≠ decode p (g x))).card : ℝ) ≤ ν * (labelCell b p).card) :
    ((changedLabels f (fun x => decode (b x) (g x))).card : ℝ) ≤
      ν * Fintype.card X := by
  classical
  have hsum :
      (∑ p, (((labelCell b p).filter (fun x => f x ≠ decode p (g x))).card : ℝ)) =
        (changedLabels f (fun x => decode (b x) (g x))).card := by
    exact_mod_cast sum_fiber_decoding_error_card b f g decode
  have hcells : (∑ p, ((labelCell b p).card : ℝ)) = Fintype.card X := by
    have hnat : (∑ p, (labelCell b p).card) = Fintype.card X := by
      simpa only [labelCell, Finset.mem_univ, Finset.filter_true, Finset.card_univ] using
        Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset X) Finset.univ b
    exact_mod_cast hnat
  rw [← hsum]
  calc
    _ ≤ ∑ p, ν * (labelCell b p).card := Finset.sum_le_sum fun p _ => herror p
    _ = ν * Fintype.card X := by rw [← Finset.mul_sum, hcells]

/-- Empty fibres need no separate approximation hypothesis. -/
theorem decoded_label_edit_bound_of_nonempty_fibers
    {B : Type v} [Fintype B] {C : Type w} {D : Type z}
    (b : X → B) (f : X → C) (g : X → D) (decode : B → D → C) {ν : ℝ}
    (herror : ∀ p, (labelCell b p).Nonempty →
      (((labelCell b p).filter (fun x => f x ≠ decode p (g x))).card : ℝ) ≤
        ν * (labelCell b p).card) :
    ((changedLabels f (fun x => decode (b x) (g x))).card : ℝ) ≤
      ν * Fintype.card X := by
  apply decoded_label_edit_bound_of_fiber_bounds b f g decode
  intro p
  by_cases hp : (labelCell b p).Nonempty
  · exact herror p hp
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hp, Finset.filter_empty,
      Finset.card_empty, Nat.cast_zero, mul_zero, le_refl]

/-- A composed decoder can fail only at an earlier decoding error, a new
decoding error, or a change of the lower profile used by the decoder. -/
theorem changedLabels_decode_comp_subset
    {B : Type v} {C : Type w} {D : Type z} {E : Type t}
    (b b' : X → B) (f : X → C) (g : X → D) (h : X → E)
    (decode : B → D → C) (decode' : B → E → D) :
    changedLabels f (fun x => decode (b' x) (decode' (b' x) (h x))) ⊆
      changedLabels f (fun x => decode (b x) (g x)) ∪
        changedLabels g (fun x => decode' (b' x) (h x)) ∪ changedLabels b b' := by
  intro x hx
  by_contra hnot
  have hnot' :
      ¬ ((f x ≠ decode (b x) (g x) ∨ g x ≠ decode' (b' x) (h x)) ∨ b x ≠ b' x) := by
    simpa only [Finset.mem_union, mem_changedLabels] using hnot
  have hb : b x = b' x := by tauto
  have hf : f x = decode (b x) (g x) := by tauto
  have hg : g x = decode' (b' x) (h x) := by tauto
  exact (mem_changedLabels _ _ x).mp hx (by rw [hf, hb, hg])

/-- Localized composition errors add without counting colours or profiles. -/
theorem decoded_label_comp_error_bound
    {B : Type v} {C : Type w} {D : Type z} {E : Type t}
    (b b' : X → B) (f : X → C) (g : X → D) (h : X → E)
    (decode : B → D → C) (decode' : B → E → D)
    (Ω : Finset X) {ν μ κ : ℝ}
    (hfirst : ((changedLabels f (fun x => decode (b x) (g x)) ∩ Ω).card : ℝ) ≤
      ν * Ω.card)
    (hsecond : ((changedLabels g (fun x => decode' (b' x) (h x)) ∩ Ω).card : ℝ) ≤
      μ * Ω.card)
    (hbase : ((changedLabels b b' ∩ Ω).card : ℝ) ≤ κ * Ω.card) :
    ((changedLabels f (fun x => decode (b' x) (decode' (b' x) (h x))) ∩ Ω).card : ℝ) ≤
      (ν + μ + κ) * Ω.card := by
  let A := changedLabels f (fun x => decode (b x) (g x)) ∩ Ω
  let B := changedLabels g (fun x => decode' (b' x) (h x)) ∩ Ω
  let C := changedLabels b b' ∩ Ω
  have hsub : changedLabels f (fun x => decode (b' x) (decode' (b' x) (h x))) ∩ Ω ⊆
      A ∪ B ∪ C := by
    intro x hx
    obtain ⟨hbad, hΩ⟩ := Finset.mem_inter.mp hx
    have hx' := changedLabels_decode_comp_subset b b' f g h decode decode' hbad
    simpa only [A, B, C, Finset.mem_union, Finset.mem_inter] using
      (show (x ∈ changedLabels f (fun x => decode (b x) (g x)) ∧ x ∈ Ω ∨
        x ∈ changedLabels g (fun x => decode' (b' x) (h x)) ∧ x ∈ Ω) ∨
        x ∈ changedLabels b b' ∧ x ∈ Ω from by
          simp only [Finset.mem_union] at hx'; tauto)
  have hcard := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le (A ∪ B) C).trans
      (Nat.add_le_add_right (Finset.card_union_le A B) C.card))
  have hcast :
      ((changedLabels f (fun x => decode (b' x) (decode' (b' x) (h x))) ∩ Ω).card : ℝ) ≤
        (A.card : ℝ) + B.card + C.card := by exact_mod_cast hcard
  have hsum := add_le_add (add_le_add hfirst hsecond) hbase
  change (A.card : ℝ) + B.card + C.card ≤ _ at hsum
  exact hcast.trans (by simpa only [add_mul] using hsum)

/-- If the lower profile is preserved, only the two decoding losses remain. -/
theorem decoded_label_comp_error_bound_same_base
    {B : Type v} {C : Type w} {D : Type z} {E : Type t}
    (b : X → B) (f : X → C) (g : X → D) (h : X → E)
    (decode : B → D → C) (decode' : B → E → D)
    (Ω : Finset X) {ν μ : ℝ}
    (hfirst : ((changedLabels f (fun x => decode (b x) (g x)) ∩ Ω).card : ℝ) ≤
      ν * Ω.card)
    (hsecond : ((changedLabels g (fun x => decode' (b x) (h x)) ∩ Ω).card : ℝ) ≤
      μ * Ω.card) :
    ((changedLabels f (fun x => decode (b x) (decode' (b x) (h x))) ∩ Ω).card : ℝ) ≤
      (ν + μ) * Ω.card := by
  simpa only [add_zero] using
    decoded_label_comp_error_bound b b f g h decode decode' Ω
      hfirst hsecond (κ := 0) (by simp)

/-- Profile alphabets may change between rounds. The second decoder uses
the full new profile, while the old decoder uses its decoded old profile.
Only failures of that actual profile transport incur an additional loss. -/
theorem decoded_label_comp_error_bound_transport
    {B : Type v} {B' : Type l} {C : Type w} {D : Type z} {E : Type t}
    (b : X → B) (b' : X → B') (baseDecode : B' → B)
    (f : X → C) (g : X → D) (h : X → E)
    (decode : B → D → C) (decode' : B' → E → D)
    (Ω : Finset X) {ν μ κ : ℝ}
    (hfirst : ((changedLabels f (fun x => decode (b x) (g x)) ∩ Ω).card : ℝ) ≤
      ν * Ω.card)
    (hsecond : ((changedLabels g (fun x => decode' (b' x) (h x)) ∩ Ω).card : ℝ) ≤
      μ * Ω.card)
    (hbase : ((changedLabels b (fun x => baseDecode (b' x)) ∩ Ω).card : ℝ) ≤
      κ * Ω.card) :
    ((changedLabels f (fun x =>
      decode (baseDecode (b' x)) (decode' (b' x) (h x))) ∩ Ω).card : ℝ) ≤
        (ν + μ + κ) * Ω.card := by
  exact decoded_label_comp_error_bound b (fun x => baseDecode (b' x))
    f g (fun x => (b' x, h x)) decode (fun _ y => decode' y.1 y.2)
    Ω hfirst hsecond hbase

end SingletonTransfer.Regularity
