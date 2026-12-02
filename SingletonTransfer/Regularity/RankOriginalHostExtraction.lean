module

public import SingletonTransfer.Regularity.OriginalHostProfileDensity
public import SingletonTransfer.Regularity.RankReducedDensity

/-!
# Actual original-host counts give arbitrary-rank reduced extraction

Every fixed lower boundary is tested inside the original host. The binary
source agrees exactly with the original host edges on that boundary. The
actual source-success cleaning theorem consequently returns a dense
restriction of the very same reduced graph excluded by strong embedding.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {Host : Type w} [Fintype Host] [DecidableEq Host]
  {ι : Type z} {C : ι → Type t} {r : ℕ} {a : ℕ → ℕ} {q n m : ℕ}

/-- Original-source success and actual lower-profile tests produce a
dense forbidden-free restriction in every rank at least three. -/
theorem exists_rank_reduced_of_original_source
    (hr : 1 ≤ r) (F : ∀ i, KGraph (r + 2) (C i))
    (G : KGraph (r + 2) Host) (embed : Sigma V ↪ Host)
    (P : Labeling V (r + 1) a)
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j)
    (f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin 2)
    (hf : ∀ e, f e = fun x => OriginalHost.edgeColour G ((toEdge x).image embed))
    {d error γ ν ε θ σ β τ κ : ℝ}
    (hG : G.TestDense (TestSystem.completeLayer (r + 2)) d error)
    (hs : RankSourceSuccess P f q γ ν n)
    (hb : BalancedProfiles P σ) (hσ0 : 0 ≤ σ) (hσ : σ < 1)
    (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    (hγε : γ ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hbudget : γ + θ + θ / ε ≤ ε) (hτ : 0 ≤ τ) (hdτ : τ ≤ d)
    (hm : r + 2 ≤ m) (hmI : m ≤ Fintype.card I)
    (hclean : (m.choose (r + 2) : ℝ) * (ν / (θ * (1 - σ))) < β)
    (herror : error * (Fintype.card Host : ℝ) ^ (r + 2) ≤
      κ * topCellVolume r a n * (a (r + 1) : ℝ) ^ (r + 2))
    (hfree : ∀ p : Profile I r a, ReducedGraph.FreeFamily F
      ((P.topFacePartition (ha (r + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
        (hb.topLabel_surjective hσ)).regularReduced
          (fun e => relation (P.truncate (Nat.le_succ r)) p e.val)
          (fun e => relation (P.truncate (Nat.le_succ r)) p e.val ∩
            hostRelation (G.clone embed) e.val)
          (fun e _ => FaceTest q e) ε τ)) :
    ∃ R : ReducedGraph (r + 2) (Fin m),
      R.UniformDense (((d - τ) * (1 - σ) - κ - β * (1 + σ)) / (1 + σ)) ∧
        ReducedGraph.FreeFamily F R := by
  have hlabel (p : Profile I r a) (e : Face (r + 2) I) :
      relation (P.truncate (Nat.le_succ r)) p e.val ∩ labelCell (f e) 1 =
        relation (P.truncate (Nat.le_succ r)) p e.val ∩ hostRelation (G.clone embed) e.val := by
    ext x
    simp only [Finset.mem_inter, mem_labelCell, hf, OriginalHost.edgeColour_eq_one,
      mem_hostRelation, KGraph.mem_clone, card_toEdge, e.property, true_and]
  have hcounts (p : Profile I r a) (e : Face (r + 2) I) :
      d * ((relation (P.truncate (Nat.le_succ r)) p e.val).card : ℝ) -
        κ * topCellVolume r a n * (a (r + 1) : ℝ) ^ (r + 2) ≤
          (relation (P.truncate (Nat.le_succ r)) p e.val ∩ labelCell (f e) 1).card := by
    rw [hlabel]
    exact (sub_le_sub_left herror _).trans
      (originalHost_profile_count_inter (by omega : 3 ≤ r + 2) G hG embed
        (P.truncate (Nat.le_succ r)) p e)
  obtain ⟨p, χ, hχ⟩ := hs.exists_original_fixedBoundaryRegularReduced_restriction
    P ha f 1 hb hσ0 hσ hn hsize hγε hε hθ hbudget hτ hdτ hm hmI hclean hcounts
  have hH : (fun e : Face (r + 2) I =>
      relation (P.truncate (Nat.le_succ r)) p e.val ∩ labelCell (f e) 1) =
        (fun e : Face (r + 2) I => relation (P.truncate (Nat.le_succ r)) p e.val ∩
          hostRelation (G.clone embed) e.val) := funext (hlabel p)
  unfold Labeling.fixedBoundaryRegularReduced at hχ
  rw [hH] at hχ
  exact ⟨_, hχ, (hfree p).restrict χ⟩

end SingletonTransfer.Regularity.ComplexPartition
