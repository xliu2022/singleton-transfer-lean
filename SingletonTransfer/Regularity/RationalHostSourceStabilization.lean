module

public import SingletonTransfer.Regularity.RationalSourceStep
public import SingletonTransfer.Regularity.RationalRankIterationReal
public import SingletonTransfer.Regularity.SourceStabilizationBound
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

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition VertexRefinement

universe u

attribute [local instance] Classical.propDecidable

def rationalSourceClassFloor (r c m t₀ : ℕ) (ν : ℚ) : ℕ :=
  max (rationalRankMinClasses (r+2) c ν) (max m t₀)

def rationalSourceInitialDiscard (ρ : ℚ) : ℚ := min (1/4) (ρ/2)

def rationalSourceStabilizationComplexity (r c : ℕ)
    (q : (ℕ → ℕ) → ℕ → ℕ) (γ : (ℕ → ℕ) → ℕ → ℚ) (ν : ℚ)
    (lower : (Fin (r+2) → ℕ) → ℕ) (Uinit : ℕ) : ℕ :=
  sourceForwardComplexity r (rationalSourceStepBound r c q γ lower) Uinit
    (rationalRankIterationLength (r+2) c ν)

/-- From every positive number of old classes, the lower-rank constructor
gives an actual successful higher-rank source geometry with the requested
vector regularity, parent containment and true original discard budget. -/
theorem sourceStabilizationBound_of_rational_bounds
    (r c m t₀ : ℕ) (a : ℕ → ℕ)
    (q : (ℕ → ℕ) → ℕ → ℕ) (δ : (ℕ → ℕ) → ℕ → ℕ → ℚ)
    (γ : (ℕ → ℕ) → ℕ → ℚ) {ν ρ : ℚ} (hν : 0 < ν) (hρ : 0 < ρ)
    (Uinit : ℕ)
    (hinit : HostHierarchyConstructionBound.{u} r 1 m (rationalSourceClassFloor r c m t₀ ν) a
      1 (rationalSourceInitialDiscard ρ) q (fun b t j => (δ b t j : ℝ))
      (fun _ _ => 1/2) Uinit)
    (lower : (Fin (r+2) → ℕ) → ℕ)
    (hsteps : SourceStepBoundsWith.{u,u,0} r c q (fun b t j => (δ b t j : ℝ))
      (fun b t => (γ b t : ℝ)) ν (rationalRankRepairTolerance (r+2) c ν)
      (rationalRankDiscardTolerance (r+2) c ν ρ) (rationalSourceStepBound r c q γ lower)) :
    let U := rationalSourceStabilizationComplexity r c q γ ν lower Uinit
    0 < U ∧ SourceStabilizationBound.{u} r c m t₀ a q (fun b t j => (δ b t j : ℝ))
      (fun b t => (γ b t : ℝ)) ν ρ U := by
  classical
  let L := rationalRankIterationLength (r+2) c ν
  let m₀ := rationalRankMinClasses (r+2) c ν
  let ε : ℝ := rationalRankDiscardTolerance (r+2) c ν ρ
  let α : ℝ := rationalSourceInitialDiscard ρ
  obtain ⟨_hL,_hm₀,_hrm₀,hcollision,_hξ,hε,_hεone,hsum,hcap,hbudget⟩ :=
    rationalRankIterationBudget_real (r+2) c hν hρ
  have hαeq : α = min (1/4) ((ρ : ℝ)/2) := by
    simp only [α,rationalSourceInitialDiscard,Rat.cast_min,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  have hαquarter : α ≤ 1/4 := by rw [hαeq]; exact min_le_left _ _
  have hαhalf : α ≤ (ρ : ℝ)/2 := by rw [hαeq]; exact min_le_right _ _
  let m₁ := rationalSourceClassFloor r c m t₀ ν
  have hm₀m₁ : m₀ ≤ m₁ := Nat.le_max_left _ _
  have hfloor : max m t₀ ≤ m₁ := Nat.le_max_right _ _
  have hsum' : (L : ℝ)*ε < α := by rw [hαeq]; exact hsum
  obtain ⟨hU,hcore⟩ := source_stabilization_from_given_bounds.{u,u,0}
    r c m₁ L Uinit q (fun b t j => (δ b t j : ℝ)) (fun b t => (γ b t : ℝ))
    (rationalSourceStepBound r c q γ lower) hsteps (hcollision.trans hm₀m₁) hε.le
    hαquarter hsum' (fun t ht => hbudget t (hm₀m₁.trans ht)) hcap
  refine ⟨hU,?_⟩
  intro K d hd
  let Kconfig : (Fin (r + 2) → ℕ) → ℕ := fun z =>
    K (configurationAlphabet r z) (max 1 (z 0))
  obtain ⟨Ncore, _hNcore, hrun⟩ := hcore Kconfig d hd
  obtain ⟨N, hN, hstart⟩ := hinit (fun _ _ => Ncore) d hd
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
    hInv.discard_total hε.le hαhalf hsum'
      (Nat.le_of_lt hi),
    hInv.2.2.2.2, hterminal, hsuccess⟩

end SingletonTransfer.Regularity.RankHostGeometry
