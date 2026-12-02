module

public import SingletonTransfer.Palette.Blowup
public import SingletonTransfer.Palette.Collision
public import SingletonTransfer.Hypergraph.Uniform
public import SingletonTransfer.Constructions.RootCapacity

/-!
# Simple root extensions approximate the full root capacity

The data colors are copied and their weights are divided equally. Roots stay
fixed. A weighted union bound controls the tuples deleted to obtain a simple
hypergraph. We use the convenient bound `k^2/L`; its convergence to zero is the
only estimate needed in the capacity argument.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u
variable {k q L : ℕ} {V : Type u} [Fintype V]

theorem rainbowPart_rootExtension (P : Palette k V) (q : ℕ) :
    (P.rootExtension q).rainbowPart = P.simpleRootExtension q := by
  have he : (P.rootExtension q).rainbowPart.tuples = (P.simpleRootExtension q).tuples := by
    ext t
    simp
  exact congrArg Palette.mk he

noncomputable def simpleRootHom (P : Palette k V) (q : ℕ) :
    Hom (P.simpleRootExtension q) (P.rootExtension q) where
  toFun := id
  map_tuple := fun _ ht => (mem_simpleRootExtension.mp ht).1

/-- The ordinary approximation maps back to the original full extension. -/
noncomputable def simpleRootBlowupHom (P : Palette k V) (L q : ℕ) :
    Hom ((P.blowup L).simpleRootExtension q) (P.rootExtension q) :=
  ((cloneProjection P Prod.fst).rootExtension q).comp
    (simpleRootHom (P.blowup L) q)

theorem lagrangian_simpleRootExtension_blowup_le (P : Palette k V) :
    lagrangian ((P.blowup L).simpleRootExtension q) ≤ lagrangian (P.rootExtension q) :=
  (simpleRootBlowupHom P L q).lagrangian_le

/-- Requiring injectivity only loses collisions between data copies. -/
theorem weightedValue_simpleRootExtension_blowup_ge (P : Palette k V)
    {w : V ⊕ Fin q → ℝ} (hw : IsProbabilityWeight w) (hL : 0 < L) :
    weightedValue (P.rootExtension q) w - (k : ℝ) ^ 2 / L ≤
      weightedValue ((P.blowup L).simpleRootExtension q) (rootLiftWeight L w) := by
  let A : Set ((V × Fin L) ⊕ Fin q) := Set.range Sum.inl
  have hmax : ∀ x ∈ A, rootLiftWeight L w x ≤ 1 / (L : ℝ) := by
    rintro x ⟨v, rfl⟩
    exact div_le_div_of_nonneg_right (hw.le_one (Sum.inl v.1)) (Nat.cast_nonneg _)
  have hA : ∀ t ∈ ((P.blowup L).rootExtension q).tuples,
      ∀ i j, i ≠ j → t i = t j → t i ∈ A := by
    intro t ht i j hij he
    cases hti : t i with
    | inl x => exact ⟨x, rfl⟩
    | inr r =>
      exact (hij (rootExtension_distinctRoots (P.blowup L) ht i j r hti
        (he.symm.trans hti))).elim
  have h := weightedValue_rainbowPart_ge ((P.blowup L).rootExtension q) A
    (hw.rootLiftWeight hL) (by positivity : 0 ≤ 1 / (L : ℝ)) hmax hA
  rw [weightedValue_rootExtension_blowup P w hL] at h
  rw [rainbowPart_rootExtension] at h
  simpa only [mul_one_div] using h

/-- Quantitative approximation of the Lagrangian, with the roots kept fixed. -/
theorem lagrangian_simpleRootExtension_blowup_ge [Nonempty V] (P : Palette k V)
    (hL : 0 < L) :
    lagrangian (P.rootExtension q) - (k : ℝ) ^ 2 / L ≤
      lagrangian ((P.blowup L).simpleRootExtension q) := by
  obtain ⟨w, hw, he⟩ := exists_weightedValue_eq_lagrangian (P.rootExtension q)
  have h := weightedValue_simpleRootExtension_blowup_ge P hw hL
  rw [he] at h
  exact h.trans (weightedValue_le_lagrangian _ (hw.rootLiftWeight hL))

/-- Every full root capacity can be approached by actual simple extensions. -/
theorem exists_simpleRootExtension_blowup_approx [Nonempty V] (P : Palette k V)
    (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧
      lagrangian (P.rootExtension q) - ε <
        lagrangian ((P.blowup L).simpleRootExtension q) ∧
      lagrangian ((P.blowup L).simpleRootExtension q) ≤ lagrangian (P.rootExtension q) := by
  obtain ⟨L, hL⟩ := exists_nat_gt ((k : ℝ) ^ 2 / ε + 1)
  have hLreal : 0 < (L : ℝ) := lt_of_le_of_lt (by positivity) hL
  have hLnat : 0 < L := Nat.cast_pos.mp hLreal
  have herr : (k : ℝ) ^ 2 / L < ε := by
    apply (div_lt_iff₀ hLreal).mpr
    have hquot : (k : ℝ) ^ 2 / ε < (L : ℝ) := by linarith
    have := (div_lt_iff₀ hε).mp hquot
    nlinarith
  refine ⟨L, hLnat, ?_, lagrangian_simpleRootExtension_blowup_le P⟩
  exact (sub_lt_sub_left herr _).trans_le
    (lagrangian_simpleRootExtension_blowup_ge P hLnat)

end SingletonTransfer.Palette

namespace SingletonTransfer.KGraph

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- The actual unordered k-graph: blow up its data vertices, adjoin q distinct
roots, and retain precisely the simple tuples from the root extension. -/
noncomputable def rootBlowup (G : KGraph k V) (L q : ℕ) : KGraph k ((V × Fin L) ⊕ Fin q) :=
  ((G.toPalette.blowup L).simpleRootExtension q).toKGraph
    (Palette.rainbow_simpleRootExtension _)

theorem rootBlowup_toPalette (G : KGraph k V) (L q : ℕ) :
    (G.rootBlowup L q).toPalette = (G.toPalette.blowup L).simpleRootExtension q :=
  Palette.toKGraph_toPalette (Palette.rainbow_simpleRootExtension _)
    (G.toPalette_symmetric.blowup.simpleRootExtension)

/-- In the ordinary hypergraph model, Φ is approached by the actual finite
data blowups with the same q roots. -/
theorem exists_rootBlowup_lagrangian_approx [Nonempty V] (G : KGraph k V) (q : ℕ)
    (hq : 0 < q) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧
      phi q k (Palette.lagrangian G.toPalette) - ε <
        Palette.lagrangian (G.rootBlowup L q).toPalette ∧
      Palette.lagrangian (G.rootBlowup L q).toPalette ≤
        phi q k (Palette.lagrangian G.toPalette) := by
  obtain ⟨L, hL, hlo, hhi⟩ :=
    Palette.exists_simpleRootExtension_blowup_approx G.toPalette q hε
  refine ⟨L, hL, ?_, ?_⟩
  · simpa only [rootBlowup_toPalette,
      ← Palette.lagrangian_rootExtension_eq_phi G.toPalette q hq hk] using hlo
  · simpa only [rootBlowup_toPalette,
      ← Palette.lagrangian_rootExtension_eq_phi G.toPalette q hq hk] using hhi

omit [DecidableEq V] in
theorem rootBlowup_vertex_card (L q : ℕ) :
    Fintype.card ((V × Fin L) ⊕ Fin q) = Fintype.card V * L + q := by
  simp

end SingletonTransfer.KGraph
