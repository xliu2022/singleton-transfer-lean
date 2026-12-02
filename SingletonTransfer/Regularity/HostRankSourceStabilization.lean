module

public import SingletonTransfer.Regularity.RankHostSourceStep
public import SingletonTransfer.Regularity.ParentEmbeddingFactorization

/-!
# Actual arbitrary-rank original-host source stabilization from construction

The lower-rank construction supplies both an initial genuine geometry and
every actual repair step. Finite stopping is therefore unconditional under
that single rank induction hypothesis. Original parent indices and unary
colours are preserved together, and the final real parent coordinates are
recovered from the same host embedding. The complexity bound precedes all
terminal class-order and divisibility requests.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition VertexRefinement

universe u

attribute [local instance] Classical.propDecidable

/-- From every positive number of old classes, the lower-rank constructor
gives an actual successful higher-rank source geometry with the requested
vector regularity, parent containment and true original discard budget. -/
theorem exists_host_rank_source_stabilization_of_construction
    {r : ℕ} (ih : HostHierarchyConstruction.{u} r)
    (c m t₀ : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hm : 0 < m)
    (q : (ℕ → ℕ) → ℕ → ℕ) (hq : ∀ b t, 0 < q b t)
    (δ : (ℕ → ℕ) → ℕ → ℕ → ℝ) (hδ : ∀ b t j, 0 < δ b t j)
    (γ : (ℕ → ℕ) → ℕ → ℝ) (hγ : ∀ b t, 0 < γ b t)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ U : ℕ, 0 < U ∧
      ∀ K : (ℕ → ℕ) → ℕ → ℕ, ∀ d : ℕ, 0 < d →
        ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
          ∀ (I : Type) [Fintype I] [LinearOrder I], Fintype.card I = m →
            ∀ (V : I → Type u) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (P₀ : Labeling V 1 a) (H : Finset (Sigma V) → Fin c),
                ∃ (S : RankHostGeometry.{u, u} r (Sigma V))
                  (τ : S.Index → I) (ι : ∀ j, S.Vertex j ↪ V (τ j)),
                  vertexMap τ ι = S.embedding ∧ Function.Injective (vertexMap τ ι) ∧
                  max m t₀ ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
                  S.Good (q S.alphabet (Fintype.card S.Index))
                    (δ S.alphabet (Fintype.card S.Index)) (1 / 2) ∧
                  S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) ∧
                  S.DiscardBudget ρ ∧ d ∣ S.order ∧
                  K S.alphabet (Fintype.card S.Index) ≤ S.order ∧
                  S.SourceSuccess H (q S.alphabet (Fintype.card S.Index))
                    (γ S.alphabet (Fintype.card S.Index)) ν := by
  classical
  obtain ⟨L, m₀, ξ, ε, _hL, _hm₀, _hrm₀, hcollision, hξ, hε,
    _hεone, hsum, hcap, hbudget⟩ :=
    exists_rank_iteration_budget_for_discard (r + 2) c hν hρ
  let α : ℝ := min (1 / 4) (ρ / 2)
  have hαpos : 0 < α := lt_min (by norm_num) (div_pos hρ (by norm_num))
  have hαquarter : α ≤ 1 / 4 := min_le_left _ _
  let m₁ := max m₀ (max m t₀)
  have hm₀m₁ : m₀ ≤ m₁ := Nat.le_max_left _ _
  have hfloor : max m t₀ ≤ m₁ := Nat.le_max_right _ _
  obtain ⟨Uinit, _hUinit, hinitial⟩ := ih 1 m m₁ a (by decide) hm 1 α
    (by norm_num) hαpos q hq δ hδ (fun _ _ => 1 / 2) (fun _ _ => by norm_num)
  have hsteps := sourceStepBounds_of_hostHierarchyConstruction.{u, u, 0}
    ih hc q hq δ hδ γ hγ hν hξ hε
  obtain ⟨U, hU, hcore⟩ := exists_source_stabilization_from_geometry.{u, u, 0}
    r c m₁ L Uinit q δ γ hsteps (hcollision.trans hm₀m₁) hε.le
      hαquarter hsum (fun t ht => hbudget t (hm₀m₁.trans ht)) hcap
  refine ⟨U, hU, ?_⟩
  intro K d hd
  let Kconfig : (Fin (r + 2) → ℕ) → ℕ := fun z =>
    K (configurationAlphabet r z) (max 1 (z 0))
  obtain ⟨Ncore, _hNcore, hrun⟩ := hcore Kconfig d hd
  obtain ⟨N, hN, hstart⟩ := hinitial (fun _ _ => Ncore) d hd
  refine ⟨N, hN, ?_⟩
  intro n hn I instOriginalIndex instOriginalOrder hcard V instOriginalVertex hsize P₀ H
  let instOriginalIndexDecEq : DecidableEq I := Classical.decEq I
  obtain ⟨S₀, τ₀, ι₀, hmap₀, _hinj₀, hcount₀, hcomplex₀, hgood₀,
    hroot₀, hdiscard₀, hdiv₀, horder₀, _hsource₀⟩ :=
    hstart n hn I hcard V hsize P₀ (fun _ => 0)
  let f : Sigma V → I × Fin (a 1) := fun x => (x.1, P₀.unaryColour x.1 x.2)
  have hrootPair : S₀.CapturesRoot f := by
    intro j x y
    apply Prod.ext
    · have hx := congrArg Sigma.fst (congrFun hmap₀ ⟨j, x⟩)
      have hy := congrArg Sigma.fst (congrFun hmap₀ ⟨j, y⟩)
      exact hx.symm.trans hy
    · exact hroot₀ j x y
  obtain ⟨i, hi, S, _hreach, hInv, hsuccess, horder, hcomplex⟩ :=
    hrun (Sigma V) (I × Fin (a 1)) f H S₀ hgood₀
      ((Nat.le_max_right _ _).trans hcount₀) hrootPair hdiscard₀ hdiv₀ hcomplex₀ horder₀
  have hparent : ∀ j (x y : S.Vertex j),
      (S.embedding ⟨j, x⟩).1 = (S.embedding ⟨j, y⟩).1 := by
    intro j x y
    exact congrArg Prod.fst (hInv.2.2.1 j x y)
  have hunary : S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) := by
    intro j x y
    exact congrArg Prod.snd (hInv.2.2.1 j x y)
  let instFinalClassNonempty : ∀ j, Nonempty (S.Vertex j) := fun j =>
    Fintype.card_pos_iff.mp (by rw [S.class_card j]; exact S.order_pos)
  obtain ⟨τ, ι, hmap, hinj⟩ := exists_vertexMap_of_parent_constancy S.embedding hparent
  have hterminal : K S.alphabet (Fintype.card S.Index) ≤ S.order := by
    simpa only [Kconfig, configurationAlphabet_configuration, max_one_configuration_zero] using horder
  exact ⟨S, τ, ι, hmap, hinj, hfloor.trans hInv.2.1, hcomplex, hInv.1, hunary,
    hInv.discard_total hε.le (min_le_right _ _) hsum (Nat.le_of_lt hi),
    hInv.2.2.2.2, hterminal, hsuccess⟩

end SingletonTransfer.Regularity.RankHostGeometry
