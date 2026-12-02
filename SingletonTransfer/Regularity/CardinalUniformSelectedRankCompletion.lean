module

public import SingletonTransfer.Regularity.CardinalUniformFiberSplit
public import SingletonTransfer.Regularity.SelectedRankCompletion
public import SingletonTransfer.Regularity.HierarchyBudgets

/-!
# Selected rank completion for all bounded index types

A numerical index bound controls both the concentration cutoff and the
profile-volume denominator. The actual index type and all host data are
supplied only after the cutoff has been fixed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

local instance instCardinalSelectedRankFinDecEq (n : ℕ) : DecidableEq (Fin n) :=
  Classical.decEq _

/-- A numerical index bound bounds the number of independent profiles,
provided every used alphabet is nonempty and the unary alphabet is trivial. -/
theorem card_profile_le_card_fin (I : Type u) [Fintype I] (t s : ℕ)
    (a : ℕ → ℕ) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j) (hI : Fintype.card I ≤ t) :
    Fintype.card (Profile I s a) ≤ Fintype.card (Profile (Fin t) s a) := by
  rw [card_profile_from_two I s a ha1, card_profile_from_two (Fin t) s a ha1]
  simp only [Fintype.card_fin]
  exact Finset.prod_le_prod fun j hj =>
    Nat.pow_le_pow_right (ha j hj) (Nat.choose_le_choose j hI)

/-- A common cutoff constructs the unprescribed part of the next rank.
The selected labels need regularity on the actual old boundaries, but no
integer equitability assumption. All lower labels and selected upper labels
are preserved exactly. -/
theorem exists_cardinal_uniform_selected_rank_completion_bound
    (r q t : ℕ)
    (a : ℕ → ℕ) (δ : ℕ → ℝ) {σ σ' : ℝ} (hσ : σ < 1) (hr : 1 ≤ r)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j)
    (hq : 0 < q) (hδ : ∀ j ∈ Finset.Icc 2 r, 0 ≤ δ j)
    (hnew : 0 < δ (r + 1))
    (hbalanceBudget : σ + (t.choose (r + 1) : ℝ) * δ (r + 1) *
      Fintype.card (Profile (Fin t) (r + 1) a) ≤ σ') :
    ∃ N : ℕ, 0 < N ∧ ∀ (I : Type u) [Fintype I] [LinearOrder I],
      Fintype.card I ≤ t → ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ P : Labeling V r a, RegularCells P (fun _ => q) δ → BalancedProfiles P σ →
          ∀ (keep : Finset (Face (r + 1) I))
            (L : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1))),
            (∀ e ∈ keep, ∀ p : Profile I r a, ∀ j : Fin (a (r + 1)),
              (relation P p e.val).Nonempty →
              RegularOn ((relation P p e.val).filter (fun x => L e x = j))
                (relation P p e.val) (FacePartition.FaceTest q e)
                ((a (r + 1) : ℝ)⁻¹) (δ (r + 1))) →
            ∃ Q : Labeling V (r + 1) a,
              Q.truncate (Nat.le_succ r) = P ∧
              RegularCells Q (fun _ => q) δ ∧ ApproxEquitableCells Q δ ∧
              BalancedProfiles Q σ' ∧
              (∀ e ∈ keep, ∀ x, Q.topLabel e x = L e x) ∧
              (∀ e ∉ keep, ∀ p : Profile I r a, ∀ j : Fin (a (r + 1)),
                ((relation P p e.val).filter (fun x => Q.topLabel e x = j)).card =
                  equitableTarget (relation P p e.val).card (a (r + 1)) j) := by
  have haold : ∀ j ∈ Finset.Icc 2 r, 0 < a j := by
    intro j hj
    exact ha j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ r)⟩)
  have hatop : 0 < a (r + 1) := ha (r + 1)
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  let ρ : ℝ := (1 - σ) / Fintype.card (Profile (Fin t) r a)
  have hρ : 0 < ρ := div_pos (sub_pos.mpr hσ)
    (Nat.cast_pos.mpr (card_profile_pos (Fin t) r a ha1 haold))
  obtain ⟨N, hsplit⟩ := RandomSplit.exists_cardinal_uniform_equitable_regular_fiber_split_bound.{u, v, u}
    (r + 1) (a (r + 1)) q t (by omega) hatop hnew hρ
  refine ⟨max 1 N, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  intro I _ _ hI n hn V instV instNonempty hsize P hreg hbalance keep L hkeep
  let instCardinalRankDecEq : DecidableEq I := Classical.decEq I
  have hρI : ρ ≤ (1 - σ) / Fintype.card (Profile I r a) :=
    div_le_div_of_nonneg_left (sub_pos.mpr hσ).le
      (Nat.cast_pos.mpr (card_profile_pos I r a ha1 haold))
      (by exact_mod_cast card_profile_le_card_fin I t r a ha1 haold hI)
  have hbudgetI : σ + ((Fintype.card I).choose (r + 1) : ℝ) * δ (r + 1) *
      Fintype.card (Profile I (r + 1) a) ≤ σ' := by
    apply le_trans ?_ hbalanceBudget
    apply add_le_add le_rfl
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_choose (r + 1) hI) hnew.le
    · exact_mod_cast card_profile_le_card_fin I t (r + 1) a ha1 ha hI
    · exact Nat.cast_nonneg _
    · exact mul_nonneg (Nat.cast_nonneg _) hnew.le
  have hlocal (e : Face (r + 1) I) :
      ∃ L' : LocalVertices V e.val → Fin (a (r + 1)),
        (∀ p : Profile I r a, ∀ j : Fin (a (r + 1)),
          ((relation P p e.val).filter (fun x => L' x = j)).card =
            equitableTarget (relation P p e.val).card (a (r + 1)) j) ∧
        (∀ p : Profile I r a, ∀ j : Fin (a (r + 1)),
          (relation P p e.val).Nonempty →
          RegularOn ((relation P p e.val).filter (fun x => L' x = j))
            (relation P p e.val) (FacePartition.FaceTest q e)
            ((a (r + 1) : ℝ)⁻¹) (δ (r + 1))) := by
    have hlarge (p : Profile e.val r a)
        (hp : (labelCell (ofAssignment (P.restrict e.val)) p).Nonempty) :
        ρ * (n : ℝ) ^ (r + 1) ≤
          (labelCell (ofAssignment (P.restrict e.val)) p).card := by
      apply (mul_le_mul_of_nonneg_right hρI (by positivity)).trans
      simpa only [e.property] using hbalance.local_labelCell_volume_pow hsize e.val p hp
    obtain ⟨L', hLsize, hLreg⟩ := hsplit I hI n ((le_max_right _ _).trans hn) V
      (fun i => (hsize i).le) e (Profile e.val r a)
      (ofAssignment (P.restrict e.val)) hlarge
    have hcell (p : Profile I r a) :
        labelCell (ofAssignment (P.restrict e.val)) (restrictProfile p e.val) =
          relation P p e.val :=
      (local_labelCell_eq_fiber P e.val (restrictProfile p e.val)).trans
        (fiber_restrict_eq_relation P p e.val)
    refine ⟨L', ?_, ?_⟩
    · intro p j
      have hs := hLsize (restrictProfile p e.val) j
      rw [hcell p] at hs
      convert hs using 1
      congr 1
      ext x
      simp only [Finset.mem_filter]
    · intro p j hp
      have hs := hLreg (restrictProfile p e.val)
        (by simpa only [hcell p] using hp) j
      rw [hcell p] at hs
      convert hs using 1
      ext x
      simp only [Finset.mem_filter]
  choose L' hLsize hLreg using hlocal
  let M : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1)) :=
    fun e => if e ∈ keep then L e else L' e
  have hMreg : RegularCells (P.extend M) (fun _ => q) δ := by
    apply RegularCells.extend P M (fun _ => q) δ hreg
    intro p e j hp
    by_cases he : e ∈ keep
    · simpa only [M, ite_eq_left he] using hkeep e he p j hp
    · simpa only [M, ite_eq_right he] using hLreg e p j hp
  have hδall : ∀ j ∈ Finset.Icc 2 (r + 1), 0 ≤ δ j := by
    intro j hj
    by_cases hjr : j ≤ r
    · exact hδ j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hjr⟩)
    · have hjtop : j = r + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
      simpa only [hjtop] using hnew.le
  have hMbalance : BalancedProfiles (P.extend M) σ' :=
    balancedProfiles_succ_of_regularCells (P.extend M) (fun _ => q) δ hr hatop
      (fun _ _ => hq) hnew.le hMreg
      (by simpa only [Labeling.truncate_extend] using hbalance) hbudgetI
  refine ⟨P.extend M, P.truncate_extend M, hMreg,
    hMreg.approxEquitableCells ha (fun _ _ _ => hq) hδall, hMbalance, ?_, ?_⟩
  · intro e he x
    simp only [Labeling.topLabel_extend, M, ite_eq_left he]
  · intro e he p j
    simpa only [Labeling.topLabel_extend, M, ite_eq_right he] using hLsize e p j

end SingletonTransfer.Regularity.ComplexPartition
