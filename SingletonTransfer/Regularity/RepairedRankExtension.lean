module

public import SingletonTransfer.Regularity.DecodedRankExtension

/-!
# Extending a decoded prefix using the actual host-colour repair

The source colours supplied to the next-rank construction are the explicit
repair of the original colours on a hierarchy-capturing face partition.
Their source regularity follows from that repair, with no separate source
regularity premise. The same new hierarchy approximates the original
colours at the sum of the actual repair cost and the splitting cost.

The final alphabet is fixed before the tolerances. The actual prefix is
supplied afterwards, with the required regularity, balance, and actual
decoding error. This theorem does not construct that prefix or a
self-consistent choice of its alphabet and the earlier host-regularization
complexity.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

/-- Actual repaired host colours extend a balanced decoded prefix. The
repair's per-colour exceptional masses bound its global actual edit cost;
this cost adds to the splitting error for the original source colours.
Only the repaired source has the local relative-boundary splitting bound. -/
theorem exists_repaired_balanced_rank_extension_bound
    (r c q : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (b : ℕ → ℕ) (δ : ℕ → ℝ) {σ σ' : ℝ} (hσ : σ < 1)
    (hr : 1 ≤ r) (hc : 0 < c) (hb1 : b 1 = 1)
    (hb : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < b j)
    (hq : 0 < q) (hδ : ∀ j ∈ Finset.Icc 2 r, 0 ≤ δ j)
    (hnew : 0 < δ (r + 1))
    (hbalanceBudget : σ + ((Fintype.card I).choose (r + 1) : ℝ) * δ (r + 1) *
      Fintype.card (Profile I (r + 1) b) ≤ σ') :
    ∃ τ : ℝ, 0 < τ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ (a : ℕ → ℕ) (t : ℕ) (P : Labeling V r a)
          (A : FacePartition (r + 1) I V) (ht : ∀ X, A.size X ≤ t),
          A.CapturesHierarchy P →
          ∀ (Q : Labeling V r b)
            (D : ∀ Y : ↥(completeFaces (I := I) r),
              Profile Y.val r b → Fin (absorbedAlphabet a (r + 1) t Y.val.card)),
            RegularCells Q (fun _ => q) δ → BalancedProfiles Q σ →
            (∀ Y, ((changedLabels ((P.absorbFacePartition A ht).label Y)
              (fun x => D Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
                τ * Fintype.card (LocalVertices V Y.val)) →
            ∀ (f : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin c)
              (c₀ : Fin c) (ν : ℝ),
              (∀ e, (∑ j : Fin c, A.irregularMass e Finset.univ
                (fun p => RegularOn (labelCell (f e) j) (A.cell e p)
                  (FacePartition.FaceTest q e)
                  (relativeDensity (labelCell (f e) j) (A.cell e p)) τ)) ≤
                    ν * Fintype.card (LocalVertices V e.val)) →
              let g := A.repairCellLabels f (fun _ => c₀) q τ
              ∃ (R : Labeling V (r + 1) b)
                (decode : ∀ e : Face (r + 1) I,
                  Profile e.val r b → Fin (b (r + 1)) → Fin c),
                R.truncate (Nat.le_succ r) = Q ∧
                RegularCells R (fun _ => q) δ ∧ ApproxEquitableCells R δ ∧
                BalancedProfiles R σ' ∧
                (∀ e p j, ((relation Q p e.val).filter (fun x => R.topLabel e x = j)).card =
                  equitableTarget (relation Q p e.val).card (b (r + 1)) j) ∧
                (∀ e p, (((relation Q p e.val).filter
                  (fun x => g e x ≠ decode e (restrictProfile p e.val) (R.topLabel e x))).card : ℝ) ≤
                    (2 * c / b (r + 1) : ℝ) * (relation Q p e.val).card) ∧
                (∀ e, ((changedLabels (g e) (fun x =>
                  decode e (ofAssignment (Q.restrict e.val) x) (R.topLabel e x))).card : ℝ) ≤
                    (2 * c / b (r + 1) : ℝ) * Fintype.card (LocalVertices V e.val)) ∧
                (∀ e, ((changedLabels (f e) (fun x =>
                  decode e (ofAssignment (Q.restrict e.val) x) (R.topLabel e x))).card : ℝ) ≤
                    (ν + 2 * c / b (r + 1) : ℝ) * Fintype.card (LocalVertices V e.val)) := by
  obtain ⟨τ, hτ, N, hN, hstep⟩ := exists_uniform_decoded_rank_extension_bound.{u, v}
    r c q I b δ hσ hr hc hb1 hb hq hδ hnew hbalanceBudget
  refine ⟨τ, hτ, N, hN, ?_⟩
  intro n hn V instV instNonempty hsize a t P A ht hA Q D hreg hbalance hedit f c₀ ν hmass
  let g := A.repairCellLabels f (fun _ => c₀) q τ
  have hsource : ∀ (e : Face (r + 1) I)
      (p : Profile I r (absorbedAlphabet a (r + 1) t)) (i : Fin c),
      RegularOn
        ((relation (P.absorbFacePartition A ht) p e.val).filter (fun x => g e x = i))
        (relation (P.absorbFacePartition A ht) p e.val) (FacePartition.FaceTest q e)
        (relativeDensity
          ((relation (P.absorbFacePartition A ht) p e.val).filter (fun x => g e x = i))
          (relation (P.absorbFacePartition A ht) p e.val)) τ := by
    intro e p i
    exact regularOn_repaired_colour_absorbed_relation (k := r + 1) P A ht hA (by omega)
      f c₀ q hτ e p i
  have hstep' := hstep n hn V hsize (absorbedAlphabet a (r + 1) t)
    (P.absorbFacePartition A ht) Q D hreg hbalance
  have hstep'' := hstep' hedit
  obtain ⟨R, decode, htrunc, hRreg, hReq, hRbalance, hsizeR, hlocal, hglobal⟩ :=
    hstep'' g hsource
  refine ⟨R, decode, htrunc, hRreg, hReq, hRbalance, hsizeR, hlocal, hglobal, ?_⟩
  intro e
  have hrepair : ((changedLabels (f e) (g e)).card : ℝ) ≤
      ν * Fintype.card (LocalVertices V e.val) := by
    have heq : changedLabels (g e) (f e) =
        Finset.univ.filter (fun x => A.repairCellLabels f (fun _ => c₀) q τ e x ≠ f e x) := by
      ext x
      simp only [mem_changedLabels, Finset.mem_filter, Finset.mem_univ, true_and, g]
    rw [changedLabels_comm (f e) (g e), heq]
    exact (A.repairCellLabels_change_le f (fun _ => c₀) q τ e).trans (hmass e)
  simpa only [Finset.inter_univ, Finset.card_univ] using
    decoded_label_comp_error_bound_same_base
      (fun _ : LocalVertices V e.val => ()) (f e) (g e)
      (fun x => decode e (ofAssignment (Q.restrict e.val) x) (R.topLabel e x))
      (fun _ x => x) (fun _ x => x) Finset.univ
      (by simpa only [Finset.inter_univ, Finset.card_univ] using hrepair)
      (by simpa only [Finset.inter_univ, Finset.card_univ] using hglobal e)

end SingletonTransfer.Regularity.ComplexPartition
