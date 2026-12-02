module

public import SingletonTransfer.Regularity.LabelEditBounds
public import SingletonTransfer.Regularity.ComplexRefinementFibers
public import SingletonTransfer.Regularity.FaceTestAmbientEdits
public import SingletonTransfer.Regularity.PolyadClique

/-!
# Exact discrepancy aggregation over disjoint cells

Actual edge counts and test counts add exactly across a disjoint cover.
Consequently the errors are weighted by the actual cell sizes, including
empty cells. A change from a cell's density to the common target density
costs only that density difference times its size. Uncontrolled cells may
instead pay their entire volume. No factor depending on the number of
cells or tests is introduced by aggregation.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

section FiniteSets

variable {X : Type u} [DecidableEq X] {B : Type v}

/-- Discrepancy is exactly additive on a finite disjoint family. -/
theorem discrepancy_biUnion_of_disjoint (E : Finset X) (S : Finset B)
    (cell : B → Finset X) (d : ℝ)
    (hdisjoint : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → Disjoint (cell b) (cell c)) :
    discrepancy E (S.biUnion cell) d = ∑ b ∈ S, discrepancy E (cell b) d := by
  have hcard := Finset.card_biUnion hdisjoint
  have hinter : ∀ b ∈ S, ∀ c ∈ S, b ≠ c →
      Disjoint (E ∩ cell b) (E ∩ cell c) := by
    intro b hb c hc hbc
    exact (hdisjoint b hb c hc hbc).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hcardE := Finset.card_biUnion hinter
  simp only [discrepancy, Finset.inter_biUnion, hcardE, hcard, Nat.cast_sum,
    Finset.mul_sum, Finset.sum_sub_distrib]

/-- A common coarse target is obtained by summing actual cell errors and
actual density-shift costs, with no loss depending on the number of cells. -/
theorem discrepancyOn_of_disjoint_cells
    (E Ω : Finset X) (S : Finset B) (cell : B → Finset X)
    (test : Finset X → Prop) (testCell : B → Finset X → Prop)
    (dCell εCell : B → ℝ) (d ε : ℝ)
    (hdisjoint : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → Disjoint (cell b) (cell c))
    (hcover : S.biUnion cell = Ω)
    (hinter : ∀ T, test T → T ⊆ Ω → ∀ b ∈ S, testCell b (T ∩ cell b))
    (hdisc : ∀ b ∈ S, DiscrepancyOn E (cell b) (testCell b) (dCell b) (εCell b))
    (hbudget : (∑ b ∈ S, (εCell b + |dCell b - d|) * (cell b).card) ≤
      ε * Ω.card) :
    DiscrepancyOn E Ω test d ε := by
  intro T hT hTΩ
  have hTcover : S.biUnion (fun b => T ∩ cell b) = T := by
    rw [← Finset.inter_biUnion, hcover, Finset.inter_eq_left.mpr hTΩ]
  have hTdisjoint : ∀ b ∈ S, ∀ c ∈ S, b ≠ c →
      Disjoint (T ∩ cell b) (T ∩ cell c) := by
    intro b hb c hc hbc
    exact (hdisjoint b hb c hc hbc).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hsum := discrepancy_biUnion_of_disjoint E S (fun b => T ∩ cell b) d hTdisjoint
  rw [hTcover] at hsum
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans hbudget)
  intro b hb
  have hshift := (hdisc b hb).edit_density (F := E) (d' := d)
    (η := 0) (σ := |dCell b - d|) (by simp) le_rfl
  simpa only [add_zero] using
    hshift (T ∩ cell b) (hinter T hT hTΩ b hb) Finset.inter_subset_right

/-- A squared aggregate discrepancy budget gives relative coarse regularity.
Individual cells may be empty; only the coarse ambient must be nonempty. -/
theorem regularOn_of_disjoint_cells
    (E Ω : Finset X) (S : Finset B) (cell : B → Finset X)
    (test : Finset X → Prop) (testCell : B → Finset X → Prop)
    (dCell εCell : B → ℝ) (d γ : ℝ)
    (hdisjoint : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → Disjoint (cell b) (cell c))
    (hcover : S.biUnion cell = Ω)
    (hinter : ∀ T, test T → T ⊆ Ω → ∀ b ∈ S, testCell b (T ∩ cell b))
    (hdisc : ∀ b ∈ S, DiscrepancyOn E (cell b) (testCell b) (dCell b) (εCell b))
    (hbudget : (∑ b ∈ S, (εCell b + |dCell b - d|) * (cell b).card) ≤
      γ ^ 2 * Ω.card) (hΩ : Ω.Nonempty) (hγ : 0 < γ) :
    RegularOn E Ω test d γ :=
  (discrepancyOn_of_disjoint_cells E Ω S cell test testCell dCell εCell d
    (γ ^ 2) hdisjoint hcover hinter hdisc hbudget).regularOn hΩ hγ

/-- Uncontrolled cells pay their full actual volume. Controlled cells pay
their discrepancy and density shift; the two costs add without overlap. -/
theorem discrepancyOn_of_good_disjoint_cells
    (E Ω : Finset X) (S good : Finset B) (cell : B → Finset X)
    (test : Finset X → Prop) (testCell : B → Finset X → Prop)
    (dCell εCell : B → ℝ) (d ε : ℝ)
    (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hdisjoint : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → Disjoint (cell b) (cell c))
    (hcover : S.biUnion cell = Ω)
    (hinter : ∀ T, test T → T ⊆ Ω → ∀ b ∈ S, testCell b (T ∩ cell b))
    (hdisc : ∀ b ∈ S, b ∈ good →
      DiscrepancyOn E (cell b) (testCell b) (dCell b) (εCell b))
    (hbudget : (∑ b ∈ S, if b ∈ good then
        (εCell b + |dCell b - d|) * (cell b).card else (cell b).card) ≤
      ε * Ω.card) :
    DiscrepancyOn E Ω test d ε := by
  apply discrepancyOn_of_disjoint_cells E Ω S cell test testCell
    (fun b => if b ∈ good then dCell b else d)
    (fun b => if b ∈ good then εCell b else 1) d ε hdisjoint hcover hinter
  · intro b hb
    by_cases hg : b ∈ good
    · simpa only [ite_eq_left hg] using hdisc b hb hg
    · simp only [ite_eq_right hg]
      intro T _ hT
      simpa only [one_mul] using (abs_discrepancy_le_card E T hd).trans
        (show (T.card : ℝ) ≤ (cell b).card by exact_mod_cast Finset.card_le_card hT)
  · simpa only [ite_add_ite, sub_self, abs_zero, add_zero, one_mul, ite_mul,
      apply_ite (fun x => |x - d|)] using hbudget

variable [Fintype X] [Fintype B]

/-- Actual label fibers, intersected with any ambient, are a disjoint cover.
The global case is obtained by taking `Ω = univ`. -/
theorem discrepancyOn_of_label_cells
    (label : X → B) (E Ω : Finset X)
    (test : Finset X → Prop) (testCell : B → Finset X → Prop)
    (dCell εCell : B → ℝ) (d ε : ℝ)
    (hinter : ∀ T, test T → T ⊆ Ω → ∀ b,
      testCell b (T ∩ (labelCell label b ∩ Ω)))
    (hdisc : ∀ b, DiscrepancyOn E (labelCell label b ∩ Ω)
      (testCell b) (dCell b) (εCell b))
    (hbudget : (∑ b, (εCell b + |dCell b - d|) * (labelCell label b ∩ Ω).card) ≤
      ε * Ω.card) :
    DiscrepancyOn E Ω test d ε := by
  apply discrepancyOn_of_disjoint_cells E Ω Finset.univ
    (fun b => labelCell label b ∩ Ω) test testCell dCell εCell d ε
  · intro b _ c _ hbc
    apply Finset.disjoint_left.mpr
    intro x hxb hxc
    exact hbc (((mem_labelCell label b x).mp (Finset.mem_inter.mp hxb).1).symm.trans
      ((mem_labelCell label c x).mp (Finset.mem_inter.mp hxc).1))
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
      mem_labelCell]
    exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨label x, rfl, hx⟩⟩
  · intro T hT hTΩ b _
    exact hinter T hT hTΩ b
  · intro b _
    exact hdisc b
  · exact hbudget

end FiniteSets

namespace ComplexPartition

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {s : ℕ} {a b : ℕ → ℕ}

/-- Exact fine-to-coarse discrepancy aggregation uses the same actual
global-assignment fibers as the existing cardinality identities. -/
theorem Labeling.Refines.sum_discrepancy_inter_fiber_eq
    {P : Labeling V s a} {Q : Labeling V s b} (hQP : Q.Refines P)
    (p : Profile I s a) (E T : Finset (∀ i, V i)) (d : ℝ) :
    (∑ z ∈ hQP.profilesAbove p, discrepancy E (T ∩ fiber Q z.val) d) =
      discrepancy E (T ∩ fiber P p) d := by
  simp only [discrepancy, ← Finset.inter_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hQP.sum_cast_card_inter_fiber_eq]

/-- An actual hierarchy refinement aggregates discrepancy on its realized
fine fibers. No equal-fiber-size or lower volume hypothesis is used. -/
theorem Labeling.Refines.discrepancyOn_fiber
    {P : Labeling V s a} {Q : Labeling V s b} (hQP : Q.Refines P)
    (p : Profile I s a) (E : Finset (∀ i, V i))
    (test : Finset (∀ i, V i) → Prop)
    (testCell : Set.range (ofAssignment Q) → Finset (∀ i, V i) → Prop)
    (dCell εCell : Set.range (ofAssignment Q) → ℝ) (d ε : ℝ)
    (hinter : ∀ T, test T → T ⊆ fiber P p →
      ∀ z ∈ hQP.profilesAbove p, testCell z (T ∩ fiber Q z.val))
    (hdisc : ∀ z ∈ hQP.profilesAbove p,
      DiscrepancyOn E (fiber Q z.val) (testCell z) (dCell z) (εCell z))
    (hbudget : (∑ z ∈ hQP.profilesAbove p,
      (εCell z + |dCell z - d|) * (fiber Q z.val).card) ≤ ε * (fiber P p).card) :
    DiscrepancyOn E (fiber P p) test d ε := by
  apply discrepancyOn_of_disjoint_cells E (fiber P p) (hQP.profilesAbove p)
    (fun z => fiber Q z.val) test testCell dCell εCell d ε
    ?_ (hQP.biUnion_fiber_eq p) hinter hdisc hbudget
  intro z _ w _ hzw
  exact fibers_disjoint Q (fun h => hzw (Subtype.ext h))

end ComplexPartition

namespace FacePartition

variable {k q : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- The fine polyad cells contained in a specified coarse polyad. Empty
fine cells are retained and contribute zero to every volume sum. -/
def Refines.profilesInCell {P Q : FacePartition k I V} (_hQP : Q.Refines P)
    (e : Face k I) (p : P.Profile e) : Finset (Q.Profile e) :=
  Finset.univ.filter fun z => Q.cell e z ⊆ P.cell e p

@[simp] theorem Refines.mem_profilesInCell {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) (p : P.Profile e) (z : Q.Profile e) :
    z ∈ hQP.profilesInCell e p ↔ Q.cell e z ⊆ P.cell e p := by
  simp only [profilesInCell, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A coarse polyad is exactly the disjoint union of its contained fine
polyads, including when the coarse cell is empty. -/
theorem Refines.biUnion_cell_eq {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) (p : P.Profile e) :
    (hQP.profilesInCell e p).biUnion (Q.cell e) = P.cell e p := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨z, hz, hx⟩
    exact (hQP.mem_profilesInCell e p z).mp hz hx
  · intro hx
    refine ⟨Q.profile e x, (hQP.mem_profilesInCell e p _).mpr ?_,
      (Q.mem_cell e _ x).mpr rfl⟩
    intro y hy
    apply (P.mem_cell e p y).mpr
    exact (hQP.profile_factors e ((Q.mem_cell e _ y).mp hy)).trans
      ((P.mem_cell e p x).mp hx)

/-- Every actual polyad cell is one face test. -/
theorem cell_isFaceTest_one (P : FacePartition k I V) (hk : 0 < k)
    (e : Face k I) (p : P.Profile e) : FaceTest 1 e (P.cell e p) :=
  (faceTest_one_iff_cliqueDomain hk e _).mpr
    ⟨P.polyadRelations e p, P.cliqueDomain_polyadRelations hk e p⟩

/-- Actual refined polyad discrepancy aggregates to the coarse polyad
without changing the number `q` of permitted face tests. -/
theorem Refines.discrepancyOn_cell {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (hk : 0 < k) (e : Face k I) (p : P.Profile e)
    (E : Finset (LocalVertices V e.val)) (dCell εCell : Q.Profile e → ℝ)
    (d ε : ℝ)
    (hdisc : ∀ z ∈ hQP.profilesInCell e p,
      DiscrepancyOn E (Q.cell e z) (FaceTest q e) (dCell z) (εCell z))
    (hbudget : (∑ z ∈ hQP.profilesInCell e p,
      (εCell z + |dCell z - d|) * (Q.cell e z).card) ≤ ε * (P.cell e p).card) :
    DiscrepancyOn E (P.cell e p) (FaceTest q e) d ε := by
  apply discrepancyOn_of_disjoint_cells E (P.cell e p) (hQP.profilesInCell e p)
    (Q.cell e) (FaceTest q e) (fun _ => FaceTest q e) dCell εCell d ε
    ?_ (hQP.biUnion_cell_eq e p) ?_ hdisc hbudget
  · intro z _ w _ hzw
    exact Q.cell_disjoint e hzw
  · intro T hT _ z _
    exact hT.inter_one hk e (Q.cell_isFaceTest_one hk e z)

/-- The squared weighted discrepancy budget gives coarse polyad regularity
with the same actual `q`-test family. -/
theorem Refines.regularOn_cell {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (hk : 0 < k) (e : Face k I) (p : P.Profile e)
    (E : Finset (LocalVertices V e.val)) (dCell εCell : Q.Profile e → ℝ)
    (d γ : ℝ)
    (hdisc : ∀ z ∈ hQP.profilesInCell e p,
      DiscrepancyOn E (Q.cell e z) (FaceTest q e) (dCell z) (εCell z))
    (hbudget : (∑ z ∈ hQP.profilesInCell e p,
      (εCell z + |dCell z - d|) * (Q.cell e z).card) ≤
        γ ^ 2 * (P.cell e p).card)
    (hΩ : (P.cell e p).Nonempty) (hγ : 0 < γ) :
    RegularOn E (P.cell e p) (FaceTest q e) d γ :=
  (hQP.discrepancyOn_cell hk e p E dCell εCell d (γ ^ 2) hdisc hbudget).regularOn hΩ hγ

end FacePartition

end SingletonTransfer.Regularity
