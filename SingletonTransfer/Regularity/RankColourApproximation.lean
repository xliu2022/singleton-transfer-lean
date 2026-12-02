module

public import SingletonTransfer.Regularity.RankExtensionExistence
public import SingletonTransfer.Regularity.UniformColourApproximation

/-!
# A regular equitable rank approximating prescribed old colours

Actual source colours are split and recycled separately inside each lower
profile boundary. Their decoders depend only on that local lower profile.
Gluing the new labels extends the hierarchy by one rank while preserving
all existing labels exactly.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

/-- Restricting an ambient colour map gives its actual filtered source cell. -/
theorem RandomSplit.cell_restrictLabel_eq_filter
    {X : Type u} [DecidableEq X] {c : ℕ} (Ω : Finset X) (f : X → Fin c) (j : Fin c) :
    RandomSplit.cell Ω (fun x => f x.val) j = Ω.filter (fun x => f x = j) := by
  ext x
  simp only [RandomSplit.mem_cell, Finset.mem_filter, exists_prop]

/-- Fibrewise decoding counts are precisely the actual changed points of
the glued total label, restricted to that old fibre. -/
theorem card_changedLabels_glueFiberLabels
    {X : Type u} {B : Type v} [Fintype X] [DecidableEq X] {c M : ℕ}
    (b : X → B) (f : X → Fin c) (χ : ∀ p, labelCell b p → Fin M)
    (decode : B → Fin M → Fin c) (p : B) :
    ((labelCell b p).filter
      (fun x => f x ≠ decode p (glueFiberLabels b χ x))).card =
        (changedLabels (fun x : labelCell b p => f x.val) (decode p ∘ χ p)).card := by
  have hmap : (changedLabels (fun x : labelCell b p => f x.val) (decode p ∘ χ p)).map
        ⟨Subtype.val, Subtype.val_injective⟩ =
      (labelCell b p).filter (fun x => f x ≠ decode p (glueFiberLabels b χ x)) := by
    ext x
    simp only [Finset.mem_map, mem_changedLabels, Function.comp_apply,
      Function.Embedding.coeFn_mk, Finset.mem_filter]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, by simpa only [glueFiberLabels_eq b χ p y] using hy⟩
    · rintro ⟨hx, hneq⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      simpa only [glueFiberLabels_eq b χ p ⟨x, hx⟩] using hneq
  rw [← hmap, Finset.card_map]

namespace RandomSplit

open FacePartition

/-- One source tolerance and cutoff simultaneously approximate arbitrary
regular old colours on every actual fibre of a boundary map. Empty fibres
have exact zero sizes and zero decoding error. -/
theorem exists_equitable_regular_fiber_colour_approximation_bound
    (k c M s : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (hk : 1 ≤ k) (hc : 0 < c) (hM : 0 < M)
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    ∃ δsrc : ℝ, 0 < δsrc ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) ≤ n) →
        ∀ (e : Face k I) (B : Type w) (b : LocalVertices V e.val → B)
          (f : LocalVertices V e.val → Fin c),
          (∀ p, (labelCell b p).Nonempty →
            ρ * (n : ℝ) ^ k ≤ (labelCell b p).card) →
          (∀ p, (labelCell b p).Nonempty → ∀ i,
            RegularOn ((labelCell b p).filter (fun x => f x = i)) (labelCell b p)
              (FaceTest s e)
              (relativeDensity ((labelCell b p).filter (fun x => f x = i))
                (labelCell b p)) δsrc) →
          ∃ (L : LocalVertices V e.val → Fin M) (decode : B → Fin M → Fin c),
            (∀ p j, ((labelCell b p).filter (fun x => L x = j)).card =
              equitableTarget (labelCell b p).card M j) ∧
            (∀ p, (labelCell b p).Nonempty → ∀ j,
              RegularOn ((labelCell b p).filter (fun x => L x = j))
                (labelCell b p) (FaceTest s e) (M : ℝ)⁻¹ γ) ∧
            (∀ p, (labelCell b p).Nonempty → ∀ j,
              ((labelCell b p).filter (fun x => L x = j)).Nonempty) ∧
            (∀ p, (((labelCell b p).filter
              (fun x => f x ≠ decode p (L x))).card : ℝ) ≤
                (2 * c / M : ℝ) * (labelCell b p).card) := by
  let : DecidableEq I := Classical.decEq I
  obtain ⟨δsrc, hδsrc, N, hN, hsplit⟩ :=
    exists_equitable_regular_colour_approximation_bound.{u, v}
      k c M s I hk hc hM hρ hγ
  refine ⟨δsrc, hδsrc, N, hN, ?_⟩
  intro n hn V instV hsize e B b f hlarge hsource
  have hlocal (p : B) :
      ∃ (χ : labelCell b p → Fin M) (decode : Fin M → Fin c),
        (∀ j, (cell (labelCell b p) χ j).card =
          equitableTarget (labelCell b p).card M j) ∧
        ((labelCell b p).Nonempty → ∀ j,
          RegularOn (cell (labelCell b p) χ j) (labelCell b p)
            (FaceTest s e) (M : ℝ)⁻¹ γ) ∧
        ((labelCell b p).Nonempty → ∀ j, (cell (labelCell b p) χ j).Nonempty) ∧
        ((changedLabels (fun x : labelCell b p => f x.val) (decode ∘ χ)).card : ℝ) ≤
          (2 * c / M : ℝ) * (labelCell b p).card := by
    by_cases hp : (labelCell b p).Nonempty
    · obtain ⟨χ, decode, hχsize, hχreg, hχne, hχedit⟩ :=
        hsplit n hn V hsize e (labelCell b p) (hlarge p hp) (fun x => f x.val)
          (fun i => by
            simpa only [cell_restrictLabel_eq_filter] using hsource p hp i)
      exact ⟨χ, decode, hχsize, fun _ => hχreg, fun _ => hχne, hχedit⟩
    · have hΩ : labelCell b p = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
      let χ : labelCell b p → Fin M :=
        fun x => False.elim (by simpa only [hΩ, Finset.notMem_empty] using x.property)
      let decode : Fin M → Fin c := fun _ => ⟨0, hc⟩
      have hcell (j : Fin M) : cell (labelCell b p) χ j = ∅ :=
        Finset.subset_empty.mp (hΩ ▸ cell_subset (labelCell b p) χ j)
      have hchanged : changedLabels (fun x : labelCell b p => f x.val) (decode ∘ χ) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x _
        simpa only [hΩ, Finset.notMem_empty] using x.property
      refine ⟨χ, decode, ?_, fun hp' => (hp hp').elim, fun hp' => (hp hp').elim, ?_⟩
      · intro j
        simp only [hcell, hΩ, Finset.card_empty, equitableTarget, Nat.zero_div,
          Nat.zero_mod, Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
      · simp only [hchanged, hΩ, Finset.card_empty, Nat.cast_zero, mul_zero, le_refl]
  choose χ decode hχsize hχreg hχne hχedit using hlocal
  refine ⟨glueFiberLabels b χ, decode, ?_, ?_, ?_, ?_⟩
  · intro p j
    rw [filter_glueFiberLabels]
    exact hχsize p j
  · intro p hp j
    rw [filter_glueFiberLabels]
    exact hχreg p hp j
  · intro p hp j
    rw [filter_glueFiberLabels]
    exact hχne p hp j
  · intro p
    rw [card_changedLabels_glueFiberLabels]
    exact hχedit p

end RandomSplit

namespace ComplexPartition

open PartiteComplex

variable {I : Type u} [Fintype I] {V : I → Type v} {r : ℕ} {a : ℕ → ℕ}

/-- The actual own-label on a new-rank face, expressed in its common alphabet. -/
def Labeling.topLabel (Q : Labeling V (r + 1) a) (e : Face (r + 1) I)
    (x : LocalVertices V e.val) : Fin (a (r + 1)) :=
  Fin.cast (congrArg a e.property) (Q.label (topFace e) x)

/-- The attached total label is exactly the new hierarchy's own-label. -/
@[simp] theorem Labeling.topLabel_extend (P : Labeling V r a)
    (L : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1)))
    (e : Face (r + 1) I) (x : LocalVertices V e.val) :
    (P.extend L).topLabel e x = L e x := by
  rw [Labeling.topLabel, label_extend_top]
  apply Fin.ext
  rfl

/-- A lower hierarchy and sufficiently regular source colours produce an
actual regular equitable next rank. Old ranks are preserved exactly; only
the new source colours incur the explicit decoded approximation error. -/
theorem exists_regular_equitable_rank_colour_approximation_bound
    (r c q : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (a : ℕ → ℕ) (δ : ℕ → ℝ) (hr : 1 ≤ r) (hc : 0 < c)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j)
    (hq : 0 < q) (hδ : ∀ j ∈ Finset.Icc 2 r, 0 ≤ δ j)
    (hnew : 0 < δ (r + 1)) :
    ∃ δsrc : ℝ, 0 < δsrc ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ P : Labeling V r a, RegularCells P (fun _ => q) δ → EquitableCells P →
          (∑ j ∈ Finset.Icc 2 r, ((Fintype.card I).choose j : ℝ) * δ j) ≤
            (1 / 2 : ℝ) / Fintype.card (Profile I r a) →
          ∀ f : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin c,
            (∀ e p, (relation P p e.val).Nonempty → ∀ i,
              RegularOn ((relation P p e.val).filter (fun x => f e x = i))
                (relation P p e.val) (FacePartition.FaceTest q e)
                (relativeDensity ((relation P p e.val).filter (fun x => f e x = i))
                  (relation P p e.val)) δsrc) →
            ∃ (Q : Labeling V (r + 1) a)
              (decode : ∀ e : Face (r + 1) I, Profile e.val r a → Fin (a (r + 1)) → Fin c),
              Q.truncate (Nat.le_succ r) = P ∧
              RegularCells Q (fun _ => q) δ ∧ EquitableCells Q ∧
              (∀ e p, (((relation P p e.val).filter
                (fun x => f e x ≠ decode e (restrictProfile p e.val) (Q.topLabel e x))).card : ℝ) ≤
                  (2 * c / a (r + 1) : ℝ) * (relation P p e.val).card) := by
  let : DecidableEq I := Classical.decEq I
  have haold : ∀ j ∈ Finset.Icc 2 r, 0 < a j := by
    intro j hj
    exact ha j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ r)⟩)
  have hatop : 0 < a (r + 1) := ha (r + 1)
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  let ρ : ℝ := (1 / 2 : ℝ) / Fintype.card (Profile I r a)
  have hL : (0 : ℝ) < Fintype.card (Profile I r a) :=
    Nat.cast_pos.mpr (card_profile_pos I r a ha1 haold)
  have hρ : 0 < ρ := div_pos (by norm_num) hL
  obtain ⟨δsrc, hδsrc, N, hN, hsplit⟩ :=
    RandomSplit.exists_equitable_regular_fiber_colour_approximation_bound.{u, v, u}
      (r + 1) c (a (r + 1)) q I (by omega) hc hatop hρ hnew
  refine ⟨δsrc, hδsrc, N, hN, ?_⟩
  intro n hn V instV instNonempty hsize P hreg heq hbudget f hsource
  have hlocal (e : Face (r + 1) I) :
      ∃ (L : LocalVertices V e.val → Fin (a (r + 1)))
        (decode : Profile e.val r a → Fin (a (r + 1)) → Fin c),
        (∀ p : Profile I r a, ∀ j : Fin (a (r + 1)),
          ((relation P p e.val).filter (fun x => L x = j)).card =
            equitableTarget (relation P p e.val).card (a (r + 1)) j) ∧
        (∀ p : Profile I r a, (relation P p e.val).Nonempty → ∀ j : Fin (a (r + 1)),
          RegularOn ((relation P p e.val).filter (fun x => L x = j))
            (relation P p e.val) (FacePartition.FaceTest q e)
            ((a (r + 1) : ℝ)⁻¹) (δ (r + 1))) ∧
        (∀ p : Profile I r a, (((relation P p e.val).filter
          (fun x => f e x ≠ decode (restrictProfile p e.val) (L x))).card : ℝ) ≤
            (2 * c / a (r + 1) : ℝ) * (relation P p e.val).card) := by
    have hlarge (p : Profile e.val r a)
        (hp : (labelCell (ofAssignment (P.restrict e.val)) p).Nonempty) :
        ρ * (n : ℝ) ^ (r + 1) ≤
          (labelCell (ofAssignment (P.restrict e.val)) p).card := by
      have h := local_labelCell_volume_pow_of_regularCells P (fun _ => q) δ
        ha1 haold (fun _ _ _ => hq) hδ hreg
        (σ := 1 / 2) (by norm_num) hbudget hsize e.val p hp
      simpa only [ρ, e.property, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using h
    have hsourceLocal (p : Profile e.val r a)
        (hp : (labelCell (ofAssignment (P.restrict e.val)) p).Nonempty) (i : Fin c) :
        RegularOn ((labelCell (ofAssignment (P.restrict e.val)) p).filter
          (fun x => f e x = i)) (labelCell (ofAssignment (P.restrict e.val)) p)
          (FacePartition.FaceTest q e)
          (relativeDensity ((labelCell (ofAssignment (P.restrict e.val)) p).filter
            (fun x => f e x = i)) (labelCell (ofAssignment (P.restrict e.val)) p)) δsrc := by
      have hp' : (fiber (P.restrict e.val) p).Nonempty := by
        simpa only [local_labelCell_eq_fiber] using hp
      obtain ⟨x, hx⟩ := exists_global_profile_of_local_fiber_nonempty P e.val p hp'
      have hcell : labelCell (ofAssignment (P.restrict e.val)) p =
          relation P (ofAssignment P x) e.val := by
        rw [← hx, local_labelCell_eq_fiber, fiber_restrict_eq_relation]
      simpa only [hcell] using hsource e (ofAssignment P x)
        (by simpa only [hcell] using hp) i
    obtain ⟨L, decode, hsizeL, hregL, _, heditL⟩ :=
      hsplit n hn V (fun i => (hsize i).le) e (Profile e.val r a)
        (ofAssignment (P.restrict e.val)) (f e) hlarge hsourceLocal
    have hcell (p : Profile I r a) :
        labelCell (ofAssignment (P.restrict e.val)) (restrictProfile p e.val) =
          relation P p e.val :=
      (local_labelCell_eq_fiber P e.val (restrictProfile p e.val)).trans
        (fiber_restrict_eq_relation P p e.val)
    refine ⟨L, decode, ?_, ?_, ?_⟩
    · intro p j
      simpa only [hcell p] using hsizeL (restrictProfile p e.val) j
    · intro p hp j
      simpa only [hcell p] using hregL (restrictProfile p e.val)
        (by simpa only [hcell p] using hp) j
    · intro p
      simpa only [hcell p] using heditL (restrictProfile p e.val)
  choose L decode hLsize hLreg hLedit using hlocal
  refine ⟨P.extend L, decode, P.truncate_extend L, ?_, ?_, ?_⟩
  · exact RegularCells.extend P L (fun _ => q) δ hreg (fun p e j hp => hLreg e p hp j)
  · exact EquitableCells.extend P L heq (fun p e j => hLsize e p j)
  · intro e p
    simpa only [Labeling.topLabel_extend] using hLedit e p

end ComplexPartition
end SingletonTransfer.Regularity
