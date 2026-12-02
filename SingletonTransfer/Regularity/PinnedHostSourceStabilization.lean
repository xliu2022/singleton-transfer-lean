module

public import SingletonTransfer.Regularity.RankHostCapturedSets

/-! # Genuine source geometries avoiding a pinned core and refining its neighborhoods -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

universe u v

attribute [local instance] Classical.propDecidable

theorem exists_pinned_host_source_stabilization
    (r : ℕ) (hr : 1 ≤ r) (c t₀ L : ℕ) (hc : 0 < c)
    (J : Type v) [Fintype J]
    (q : (ℕ → ℕ) → ℕ → ℕ) (hq : ∀ b t, 0 < q b t)
    (δ : (ℕ → ℕ) → ℕ → ℕ → ℝ) (hδ : ∀ b t j, 0 < δ b t j)
    (γ : (ℕ → ℕ) → ℕ → ℝ) (hγ : ∀ b t, 0 < γ b t)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ U : ℕ, 0 < U ∧
      ∀ K : (ℕ → ℕ) → ℕ → ℕ, ∀ d : ℕ, 0 < d →
        ∃ N : ℕ, 0 < N ∧
          ∀ (Host : Type u) [Fintype Host] [DecidableEq Host],
            N ≤ Fintype.card Host →
              ∀ (A : J → Finset Host) (pins : Finset Host), pins.card ≤ L →
                ∀ H : Finset Host → Fin c,
                  ∃ S : RankHostGeometry.{u, u} r Host,
                    t₀ ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
                    S.Good (q S.alphabet (Fintype.card S.Index))
                      (δ S.alphabet (Fintype.card S.Index)) (1 / 2) ∧
                    (∀ j, S.CapturesSet (A j)) ∧
                    (∀ i (x : S.Vertex i), S.embedding ⟨i, x⟩ ∉ pins) ∧
                    S.DiscardBudget ρ ∧ d ∣ S.order ∧
                    K S.alphabet (Fintype.card S.Index) ≤ S.order ∧
                    S.SourceSuccess H (q S.alphabet (Fintype.card S.Index))
                      (γ S.alphabet (Fintype.card S.Index)) ν := by
  classical
  obtain ⟨U, hU, hrun⟩ := exists_original_host_coloured_source_stabilization.{u, v}
    r hr c t₀ hc (Finset (Option J)) q hq δ hδ γ hγ hν hρ
  refine ⟨U, hU, ?_⟩
  intro K d hd
  obtain ⟨N, hN, hactual⟩ := hrun (fun b t => max (L + 1) (K b t)) d hd
  refine ⟨N, hN, ?_⟩
  intro Host instHostFintype instHostDecEq hsize A pins hpins H
  let sets : Option J → Finset Host := Option.rec pins A
  obtain ⟨S, hfloor, hcomplex, hgood, hcapture, hdiscard, hdiv, horder, hsuccess⟩ :=
    hactual Host hsize (membershipColour sets) H
  have hsets : ∀ j, S.CapturesSet (sets j) :=
    fun j => S.capturesSet_of_membershipColour sets hcapture j
  have hpinsCapture : S.CapturesSet pins := hsets none
  have hpinsOrder : pins.card < S.order :=
    lt_of_le_of_lt hpins ((Nat.lt_succ_self L).trans_le
      ((Nat.le_max_left _ _).trans horder))
  exact ⟨S, hfloor, hcomplex, hgood, fun j => hsets (some j),
    S.avoids_captured_small_set pins hpinsCapture hpinsOrder,
    hdiscard, hdiv, (Nat.le_max_right _ _).trans horder, hsuccess⟩

end SingletonTransfer.Regularity.RankHostGeometry
