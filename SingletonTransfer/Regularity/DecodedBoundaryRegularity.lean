module

public import SingletonTransfer.Regularity.DecodedBoundaryEdits
public import SingletonTransfer.Regularity.ComplexEditRegularity
public import SingletonTransfer.Regularity.HostColourRepair
public import SingletonTransfer.Regularity.RankTruncation

/-!
# Source regularity on decoded and modified fine boundaries

A new fine boundary is contained in its decoded boundary, but it need not
occupy most of that decoded boundary. Actual lower-label edits control only
the points newly added to the old boundary. The old discrepancy and those
edits must therefore be small relative to the volume of the new fine
boundary. Recentring at its new actual density costs a factor of two.

The last endpoint starts with the actual colour repair construction. Its
old source regularity is proved by that construction, and is then transported
to the new hierarchy's actual boundary with an explicit fine-volume budget.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators symmDiff

universe u v w

attribute [local instance] Classical.propDecidable

section ActualCounts

variable {X : Type u} [DecidableEq X]

/-- The exact finite cost of changing a boundary and relation suffices for
regularity at the new actual density. The budget uses the new fine volume,
not the possibly much larger old or decoded boundary volume. -/
theorem RegularOn.edit_ambient_at_density_of_count_budget
    {E F Ω Ω' : Finset X} {test : Finset X → Prop} {d δ ε : ℝ}
    (h : RegularOn E Ω test d δ) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hΩ' : Ω'.Nonempty)
    (hinter : ∀ B, test B → test (B ∩ Ω)) (htest : test Ω')
    (hbudget : 2 * (δ * (Ω.card : ℝ) + (Ω' \ Ω).card +
      ((E ∆ F) ∩ Ω').card) ≤ ε ^ 2 * Ω'.card) :
    RegularOn F Ω' test (relativeDensity F Ω') ε := by
  let A : ℝ := δ * (Ω.card : ℝ) + (Ω' \ Ω).card + ((E ∆ F) ∩ Ω').card
  have hold := h.discrepancyOn hd hδ
  have hcount (B : Finset X) (hB : test B) (hBΩ : B ⊆ Ω') :
      |discrepancy F B d| ≤ A := by
    simpa only [A, sub_self, abs_zero, zero_mul, add_zero] using
      hold.edit_ambient_count (F := F) (d' := d) hd hinter hB hBΩ
  have hcenter : |d - relativeDensity F Ω'| * (Ω'.card : ℝ) ≤ A := by
    have hc := hcount Ω' htest (Finset.Subset.refl Ω')
    rw [abs_discrepancy_eq, abs_sub_comm] at hc
    exact hc
  apply DiscrepancyOn.regularOn (δ := ε) ?_ hΩ' hε
  intro B hB hBΩ
  have hshift : |d - relativeDensity F Ω'| * (B.card : ℝ) ≤ A :=
    (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_le_card hBΩ) (abs_nonneg _)).trans hcenter
  have hc := hold.edit_ambient_count (F := F) (d' := relativeDensity F Ω')
    hd hinter hB hBΩ
  have htwo : |discrepancy F B (relativeDensity F Ω')| ≤ 2 * A := by
    change |discrepancy F B (relativeDensity F Ω')| ≤
      A + |d - relativeDensity F Ω'| * (B.card : ℝ) at hc
    linarith
  exact htwo.trans hbudget

/-- Global source and lower-label edit budgets are divided by the new fine
boundary volume. In particular, the old source error depends on that volume
when this sufficient budget is used. -/
theorem RegularOn.edit_ambient_at_density_of_global_budget [Fintype X]
    {E F Ω Ω' : Finset X} {test : Finset X → Prop} {d δ ε β η ρ : ℝ}
    (h : RegularOn E Ω test d δ) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hΩ' : Ω'.Nonempty)
    (hinter : ∀ B, test B → test (B ∩ Ω)) (htest : test Ω')
    (hvolume : ρ * (Fintype.card X : ℝ) ≤ Ω'.card)
    (hboundary : ((Ω' \ Ω).card : ℝ) ≤ β * Fintype.card X)
    (hsource : (((E ∆ F) ∩ Ω').card : ℝ) ≤ η * Fintype.card X)
    (hbudget : 2 * (δ + β + η) ≤ ρ * ε ^ 2) :
    RegularOn F Ω' test (relativeDensity F Ω') ε := by
  apply h.edit_ambient_at_density_of_count_budget hd hδ hε hΩ' hinter htest
  have hΩcard : (Ω.card : ℝ) ≤ Fintype.card X := by
    exact_mod_cast Finset.card_le_univ Ω
  have hold : δ * (Ω.card : ℝ) ≤ δ * Fintype.card X :=
    mul_le_mul_of_nonneg_left hΩcard hδ
  have hsum := add_le_add (add_le_add hold hboundary) hsource
  have htwice := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)
  have hscale := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg (Fintype.card X))
  have hvol := mul_le_mul_of_nonneg_left hvolume (sq_nonneg ε)
  nlinarith

/-- Restricting a colour to its ambient set leaves its actual-density
regularity unchanged. Both source and target expressions use actual cells. -/
theorem regularOn_filter_colour_iff [Fintype X]
    {C : Type v} [DecidableEq C] (f : X → C) (c : C)
    (Ω : Finset X) (test : Finset X → Prop) (δ : ℝ) :
    RegularOn (Ω.filter (fun x => f x = c)) Ω test
      (relativeDensity (Ω.filter (fun x => f x = c)) Ω) δ ↔
    RegularOn (labelCell f c) Ω test (relativeDensity (labelCell f c) Ω) δ := by
  have hfilter : Ω.filter (fun x => f x = c) = labelCell f c ∩ Ω := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, mem_labelCell]
    exact and_comm
  rw [hfilter]
  have hd : relativeDensity (labelCell f c ∩ Ω) Ω = relativeDensity (labelCell f c) Ω := by
    simp only [relativeDensity, Finset.inter_assoc, Finset.inter_self]
  rw [hd]
  exact regularOn_inter_ambient_iff

end ActualCounts

namespace ComplexPartition

open PartiteComplex

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {s : ℕ} {a b : ℕ → ℕ}

variable [LinearOrder I] [∀ i, Nonempty (V i)]

/-- Regularity transfers from the old decoded coarse boundary to the new
fine boundary. Actual source edits and actual lower-label edits are separate
costs, and the budget is normalized by the new fine volume. -/
theorem regularOn_decoded_fine_boundary_at_density
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s),
      Profile Y.val s b → Fin (a Y.val.card))
    (p : Profile I s b) (X : Finset I) (hX : 2 ≤ X.card) (q : ℕ) (hq : 0 < q)
    (E F : Finset (LocalVertices V X))
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val))
    {d δ ε ρ μ : ℝ}
    (h : RegularOn E (lowerDomain (relation P (decodeProfile decode p)) X)
      (FacePartition.FaceTest q (⟨X, rfl⟩ : Face X.card I)) d δ)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hvolume : ρ * (Fintype.card (LocalVertices V X) : ℝ) ≤
      (lowerDomain (relation Q p) X).card)
    (hsource : (((E ∆ F) ∩ lowerDomain (relation Q p) X).card : ℝ) ≤
      μ * Fintype.card (LocalVertices V X))
    (hbudget : 2 * (δ + lowerLabelEditSum η X + μ) ≤ ρ * ε ^ 2) :
    RegularOn F (lowerDomain (relation Q p) X)
      (FacePartition.FaceTest q (⟨X, rfl⟩ : Face X.card I))
      (relativeDensity F (lowerDomain (relation Q p) X)) ε := by
  have hpos : (0 : ℝ) < (lowerDomain (relation Q p) X).card :=
    (mul_pos hρ (Nat.cast_pos.mpr Fintype.card_pos)).trans_le hvolume
  have hnew : (lowerDomain (relation Q p) X).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  apply h.edit_ambient_at_density_of_global_budget hd hδ hε hnew ?_
    (lowerDomain_isFaceTest Q p _ hX hq) hvolume
    (lowerDomain_decode_leakage_bound P Q decode p X η hedit) hsource hbudget
  intro B hB
  exact hB.inter_one (by omega) _
    (lowerDomain_isFaceTest P (decodeProfile decode p) _ hX (by omega))

/-- The actual filtered colour interface accepted by rank approximation.
Old regularity is tested on the old boundary belonging to the decoded new
profile, while the conclusion uses the new fine boundary and its actual
colour density. -/
theorem regularOn_colour_on_decoded_relation
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s),
      Profile Y.val s b → Fin (a Y.val.card))
    (p : Profile I s b) {k c : ℕ} (e : Face k I) (hk : 2 ≤ k) (hs : s < k)
    (f g : LocalVertices V e.val → Fin c) (j : Fin c) (q : ℕ) (hq : 0 < q)
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val))
    {δ ε ρ μ : ℝ}
    (h : RegularOn ((relation P (decodeProfile decode p) e.val).filter (fun x => f x = j))
      (relation P (decodeProfile decode p) e.val) (FacePartition.FaceTest q e)
      (relativeDensity
        ((relation P (decodeProfile decode p) e.val).filter (fun x => f x = j))
        (relation P (decodeProfile decode p) e.val)) δ)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hvolume : ρ * (Fintype.card (LocalVertices V e.val) : ℝ) ≤
      (relation Q p e.val).card)
    (hsource : ((changedLabels f g).card : ℝ) ≤ μ * Fintype.card (LocalVertices V e.val))
    (hbudget : 2 * (δ + lowerLabelEditSum η e.val + μ) ≤ ρ * ε ^ 2) :
    RegularOn ((relation Q p e.val).filter (fun x => g x = j))
      (relation Q p e.val) (FacePartition.FaceTest q e)
      (relativeDensity ((relation Q p e.val).filter (fun x => g x = j))
        (relation Q p e.val)) ε := by
  rcases e with ⟨X, hcard⟩
  subst k
  let e : Face X.card I := ⟨X, rfl⟩
  have hsX : s < e.val.card := by rw [e.property]; exact hs
  have hX : 2 ≤ e.val.card := by rw [e.property]; exact hk
  have hold := (regularOn_filter_colour_iff f j
    (relation P (decodeProfile decode p) e.val) (FacePartition.FaceTest q e) δ).mp h
  have hsource' : (((labelCell f j ∆ labelCell g j) ∩
      lowerDomain (relation Q p) e.val).card : ℝ) ≤
      μ * Fintype.card (LocalVertices V e.val) := by
    refine le_trans ?_ hsource
    exact_mod_cast Finset.card_le_card
      ((Finset.inter_subset_left : (labelCell f j ∆ labelCell g j) ∩
        lowerDomain (relation Q p) e.val ⊆ _).trans
        (labelCell_symmDiff_subset_changedLabels f g j))
  have hreg := regularOn_decoded_fine_boundary_at_density P Q decode p e.val hX q hq
    (labelCell f j) (labelCell g j) η hedit
    (d := relativeDensity (labelCell f j) (relation P (decodeProfile decode p) e.val))
    (by simpa only [lowerDomain_eq_relation_of_rank_lt P _ e.val hsX] using hold)
    ⟨relativeDensity_nonneg _ _, relativeDensity_le_one _ _⟩ hδ hε hρ
    (by simpa only [lowerDomain_eq_relation_of_rank_lt Q _ e.val hsX] using hvolume)
    hsource' hbudget
  apply (regularOn_filter_colour_iff g j (relation Q p e.val)
    (FacePartition.FaceTest q e) ε).mpr
  simpa only [lowerDomain_eq_relation_of_rank_lt Q _ e.val hsX] using hreg

/-- The source regularity in the old repaired hierarchy is supplied by the
actual repair theorem itself. After lower-label decoding and edits it holds
on every new fine boundary satisfying the explicit fine-volume budget. -/
theorem regularOn_repaired_colour_on_decoded_relation
    {k t c : ℕ} (P : Labeling V (k - 1) a) (A : FacePartition k I V)
    (ht : ∀ X, A.size X ≤ t) (hA : A.CapturesHierarchy P) (hk : 2 ≤ k)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c) (c₀ : Fin c)
    (Q : Labeling V (k - 1) b)
    (decode : ∀ Y : ↥(completeFaces (I := I) (k - 1)),
      Profile Y.val (k - 1) b → Fin (absorbedAlphabet a k t Y.val.card))
    (p : Profile I (k - 1) b) (e : Face k I) (j : Fin c) (q : ℕ) (hq : 0 < q)
    (η : ↥(completeFaces (I := I) (k - 1)) → ℝ)
    (hedit : ∀ Y, ((changedLabels ((P.absorbFacePartition A ht).label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val))
    {δ ε ρ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hvolume : ρ * (Fintype.card (LocalVertices V e.val) : ℝ) ≤
      (relation Q p e.val).card)
    (hbudget : 2 * (δ + lowerLabelEditSum η e.val) ≤ ρ * ε ^ 2) :
    RegularOn
      ((relation Q p e.val).filter
        (fun x => A.repairCellLabels f (fun _ => c₀) q δ e x = j))
      (relation Q p e.val) (FacePartition.FaceTest q e)
      (relativeDensity
        ((relation Q p e.val).filter
          (fun x => A.repairCellLabels f (fun _ => c₀) q δ e x = j))
        (relation Q p e.val)) ε := by
  exact regularOn_colour_on_decoded_relation (P.absorbFacePartition A ht) Q decode p e
    hk (by omega) (A.repairCellLabels f (fun _ => c₀) q δ e)
    (A.repairCellLabels f (fun _ => c₀) q δ e) j q hq η hedit
    (regularOn_repaired_colour_absorbed_relation P A ht hA hk f c₀ q hδ e
      (decodeProfile decode p) j) hδ.le hε hρ hvolume
    (μ := 0) (by simp) (by simpa only [add_zero] using hbudget)

end ComplexPartition
end SingletonTransfer.Regularity
