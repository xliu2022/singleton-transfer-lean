module

public import SingletonTransfer.Regularity.CardinalUniformSelectedRankCompletion
public import SingletonTransfer.Regularity.SelectedHierarchyCompletion

/-!
# Full selected completion uniform in bounded index sets

One tolerance schedule and one class-order cutoff precede the actual index
type. A numerical bound on its cardinality controls every intermediate
profile count and balance budget, so the cutoff can be used as a later
class-order request in the monochromatic vertex refinement construction.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

local instance instCardinalSelectedHierarchyFinDecEq (n : ℕ) : DecidableEq (Fin n) :=
  Classical.decEq _

/-- Complete every unprescribed rank of an actual label template. The
selected family is downward closed, so its original boundaries stay fixed.
The explicit rank budgets keep every intermediate profile volume positive. -/
theorem exists_cardinal_uniform_selected_hierarchy_completion_bound
    (t : ℕ) (a : ℕ → ℕ) (q : ℕ)
    (δ σ : ℕ → ℝ) (ha1 : a 1 = 1) (hq : 0 < q) (hσ1 : 0 ≤ σ 1) :
    ∀ s : ℕ, 1 ≤ s →
      (∀ j ∈ Finset.Icc 2 s, 0 < a j) →
      (∀ j ∈ Finset.Icc 2 s, 0 < δ j) →
      (∀ j ∈ Finset.Icc 1 s, σ j < 1) →
      (∀ r, 1 ≤ r → r < s →
        σ r + (t.choose (r + 1) : ℝ) * δ (r + 1) *
          Fintype.card (Profile (Fin t) (r + 1) a) ≤ σ (r + 1)) →
      ∃ N : ℕ, 0 < N ∧
        ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
        ∀ n : ℕ, N ≤ n →
        ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ K : Finset (Finset I), (∀ X ∈ K, ∀ Y, Y ⊆ X → Y ∈ K) →
            ∀ T : Labeling V s a, RegularCellsOn T K (fun _ => q) δ →
              ∃ Q : Labeling V s a,
                RegularCells Q (fun _ => q) δ ∧ ApproxEquitableCells Q δ ∧
                BalancedProfiles Q (σ s) ∧ Q.AgreesOnFaces T K := by
  intro s
  induction s with
  | zero =>
      intro hs
      omega
  | succ r ih =>
      intro _hs ha hδ hσ hbudget
      by_cases hr0 : r = 0
      · subst r
        refine ⟨1, Nat.zero_lt_one, ?_⟩
        intro I _ _ _hI n _hn V _ _ _hsize K _hdown T _hT
        have hreg := RegularCells.of_rank_le_one T (fun _ => q) δ (by decide)
        refine ⟨T, hreg, hreg.approxEquitableCells ha (fun _ _ _ => hq)
          (fun j hj => (hδ j hj).le),
          (balancedProfiles_rankOne T ha1).mono_error hσ1, ?_⟩
        intro X _ x
        rfl
      · have hr : 1 ≤ r := by omega
        have haold : ∀ j ∈ Finset.Icc 2 r, 0 < a j := by
          intro j hj
          exact ha j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
            (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ r)⟩)
        have hδold : ∀ j ∈ Finset.Icc 2 r, 0 < δ j := by
          intro j hj
          exact hδ j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
            (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ r)⟩)
        have hatop : 0 < a (r + 1) :=
          ha (r + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have hδtop : 0 < δ (r + 1) :=
          hδ (r + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        obtain ⟨N0, hN0pos, hN0⟩ := ih hr haold hδold
          (fun j hj => hσ j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
            (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ r)⟩))
          (fun t ht htr => hbudget t ht (htr.trans (Nat.lt_succ_self r)))
        obtain ⟨N1, _hN1pos, hN1⟩ := exists_cardinal_uniform_selected_rank_completion_bound
          r q t a δ (hσ r (Finset.mem_Icc.mpr ⟨hr, Nat.le_succ r⟩)) hr ha1 ha hq
          (fun j hj => (hδold j hj).le) hδtop (hbudget r hr (Nat.lt_succ_self r))
        refine ⟨max N0 N1, hN0pos.trans_le (le_max_left _ _), ?_⟩
        intro I _ _ hI n hn V _ _ hsize K hdown T hT
        have hTold := hT.truncate (Nat.le_succ r) (by
          intro j hj
          have hj' := Finset.mem_Ioc.mp hj
          have heq : j = r + 1 := by omega
          simpa only [heq] using hatop)
        obtain ⟨P, hPreg, _hPeq, hPbalance, hPT⟩ :=
          hN0 I hI n ((le_max_left _ _).trans hn) V hsize K hdown
            (T.truncate (Nat.le_succ r)) hTold
        let keep : Finset (Face (r + 1) I) := Finset.univ.filter (fun e => e.val ∈ K)
        have hkeep (e : Face (r + 1) I) (he : e ∈ keep)
            (p : Profile I r a) (j : Fin (a (r + 1)))
            (hΩ : (relation P p e.val).Nonempty) :
            RegularOn ((relation P p e.val).filter (fun x => T.topLabel e x = j))
              (relation P p e.val) (FacePartition.FaceTest q e)
              ((a (r + 1) : ℝ)⁻¹) (δ (r + 1)) := by
          have heK : e.val ∈ K := (Finset.mem_filter.mp he).2
          have hrel := hPT.relation_eq hdown p e.val heK
          rw [hrel] at hΩ ⊢
          convert hT.topLabel hr hatop e heK p j hΩ using 1
          ext x
          simp only [Finset.mem_filter]
        obtain ⟨Q, hQP, hQreg, hQeq, hQbalance, hQkeep, _hQnew⟩ :=
          hN1 I hI n ((le_max_right _ _).trans hn) V hsize P hPreg hPbalance
            keep T.topLabel hkeep
        refine ⟨Q, hQreg, hQeq, hQbalance, ?_⟩
        apply Labeling.agreesOnFaces_of_truncate_topLabel Q T K
        · simpa only [hQP] using hPT
        · intro e he x
          exact hQkeep e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩) x

/-- Any fixed positive target errors and positive balance margin admit a
stronger selected-face input tolerance, chosen before the host. A template
satisfying that tolerance then has an actual full regular balanced completion. -/
theorem exists_cardinal_uniform_selected_hierarchy_completion_tolerances
    (t s : ℕ) (a : ℕ → ℕ) (q : ℕ)
    (η : ℕ → ℝ) (hs : 1 ≤ s) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j) (hq : 0 < q)
    (hη : ∀ j ∈ Finset.Icc 2 s, 0 < η j)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ δ : ℕ → ℝ, (∀ j ∈ Finset.Icc 2 s, 0 < δ j ∧ δ j ≤ η j) ∧
      ∃ N : ℕ, 0 < N ∧
        ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
        ∀ n : ℕ, N ≤ n →
        ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ K : Finset (Finset I), (∀ X ∈ K, ∀ Y, Y ⊆ X → Y ∈ K) →
            ∀ T : Labeling V s a, RegularCellsOn T K (fun _ => q) δ →
              ∃ Q : Labeling V s a,
                RegularCells Q (fun _ => q) η ∧ ApproxEquitableCells Q η ∧
                BalancedProfiles Q τ ∧ Q.AgreesOnFaces T K := by
  have hη' : ∀ j ∈ Finset.Ioc 1 s, 0 < η j := by
    intro j hj
    exact hη j (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hj).1; omega,
      (Finset.mem_Ioc.mp hj).2⟩)
  obtain ⟨δ, _hδold, hδ', hbudgetFin⟩ :=
    exists_hierarchy_balance_errors (Fin t) 1 s a η hη' hτ
  have hbudget (r : ℕ) (hr : r ≤ s) :
      (∑ j ∈ Finset.Ioc 1 r, (t.choose j : ℝ) * δ j *
        Fintype.card (Profile (Fin t) j a)) ≤ τ := by
    simpa only [Fintype.card_fin] using hbudgetFin r hr
  have hδ : ∀ j ∈ Finset.Icc 2 s, 0 < δ j ∧ δ j ≤ η j := by
    intro j hj
    exact hδ' j (Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
      (Finset.mem_Icc.mp hj).2⟩)
  let σ (r : ℕ) : ℝ := ∑ j ∈ Finset.Ioc 1 r,
    (t.choose j : ℝ) * δ j * Fintype.card (Profile (Fin t) j a)
  have hσ1 : 0 ≤ σ 1 := by simp only [σ, Finset.Ioc_self, Finset.sum_empty, le_refl]
  have hσ (r : ℕ) (hr : r ∈ Finset.Icc 1 s) : σ r < 1 :=
    (hbudget r (Finset.mem_Icc.mp hr).2).trans_lt hτ1
  have hstep (r : ℕ) (hr : 1 ≤ r) (_hrs : r < s) :
      σ r + (t.choose (r + 1) : ℝ) * δ (r + 1) *
        Fintype.card (Profile (Fin t) (r + 1) a) ≤ σ (r + 1) := by
    dsimp only [σ]
    rw [Finset.sum_Ioc_succ_top hr]
  obtain ⟨N, hN, hcomplete⟩ := exists_cardinal_uniform_selected_hierarchy_completion_bound
    t a q δ σ ha1 hq hσ1 s hs ha (fun j hj => (hδ j hj).1) hσ hstep
  refine ⟨δ, hδ, N, hN, ?_⟩
  intro I _ _ hI n hn V _ _ hsize K hdown T hT
  obtain ⟨Q, hQreg, hQeq, hQbalance, hQT⟩ :=
    hcomplete I hI n hn V hsize K hdown T hT
  exact ⟨Q, hQreg.mono_error (fun j hj => (hδ j hj).2),
    hQeq.mono_error (fun j hj => (hδ j hj).2),
    hQbalance.mono_error (hbudget s le_rfl), hQT⟩

end SingletonTransfer.Regularity.ComplexPartition
