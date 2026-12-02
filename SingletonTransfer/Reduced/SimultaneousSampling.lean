module

public import SingletonTransfer.Reduced.BadSets
public import SingletonTransfer.Reduced.SamplingBounds

/-!
# One round of simultaneous sampling

A tail estimate for each extension is turned into a single choice of
samples on a large surviving index set.  The sample length is chosen
before the desired number of surviving indices.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

/-- Natural-number cardinality form of the sampling budget, matching the
small-bad-set avoidance hypothesis exactly. -/
theorem bad_sample_card_mul_le_budget {V : Type u} [Fintype V] [Nonempty V]
    {A : Type v} [Fintype A] (f : A → V → ℝ)
    (hf : ∀ a v, f a v ∈ Set.Icc (0 : ℝ) 1) {t k r : ℕ}
    (hk : 0 < k) (ht : 0 < t) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcard : Fintype.card A ≤ r ^ (k - 1))
    (hbudget : (r : ℝ) ^ (k - 1) * Real.exp (-2 * δ ^ 2 * t) ≤
      1 / (3 * (k : ℝ))) :
    3 * k * (Finset.univ.filter (fun x : Fin t → V =>
      ∃ a, average (f a ∘ x) ≤ average (f a) - δ)).card ≤
        Fintype.card (Fin t → V) := by
  have h := bad_sample_card_le_budget f hf ht hδ hcard hbudget
  have hpos : (0 : ℝ) < 3 * (k : ℝ) := by
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity
  have hdiv : ((Finset.univ.filter (fun x : Fin t → V =>
      ∃ a, average (f a ∘ x) ≤ average (f a) - δ)).card : ℝ) ≤
      (Fintype.card V : ℝ) ^ t / (3 * (k : ℝ)) := by
    simpa only [div_mul_eq_mul_div, one_mul] using h
  have hmul := (le_div_iff₀ hpos).mp hdiv
  have hnat : (Finset.univ.filter (fun x : Fin t → V =>
      ∃ a, average (f a ∘ x) ≤ average (f a) - δ)).card * (3 * k) ≤
      Fintype.card V ^ t := by
    exact_mod_cast hmul
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.mul_comm] using hnat

/-- A prescribed sample length with the required tail budget works
simultaneously for every surviving face and extension.  Profiles may
depend on both the face and the extension. -/
theorem exists_simultaneous_samples_of_budget {k m r t : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (ht : 0 < t) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbudget : (r : ℝ) ^ (k - 1) * Real.exp (-2 * δ ^ 2 * t) ≤
      1 / (3 * (k : ℝ))) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      ∀ (C : Face (k - 1) (Fin N) → Type u)
        [∀ X, Fintype (C X)] [∀ X, Nonempty (C X)]
        (A : Face (k - 1) (Fin N) → Fin N → Type v)
        [∀ X z, Fintype (A X z)]
        (f : ∀ X z, A X z → C X → ℝ),
        (∀ X z a c, f X z a c ∈ Set.Icc (0 : ℝ) 1) →
        (∀ X z, z ∉ X.val → Fintype.card (A X z) ≤ r ^ (k - 1)) →
        ∃ M : Finset (Fin N), M.card = m ∧
          ∃ σ : ∀ X, Fin t → C X,
            ∀ X, X.val ⊆ M → ∀ z ∈ M, z ∉ X.val →
              ∀ a, average (f X z a) - δ < average (f X z a ∘ σ X) := by
  classical
  obtain ⟨N₀, hN₀⟩ := BadSets.exists_avoiding_finset_threshold k m hk hkm
  refine ⟨N₀, ?_⟩
  intro N hN C _ _ A _ f hf hcard
  let B (X : Face (k - 1) (Fin N)) (z : Fin N) : Finset (Fin t → C X) :=
    Finset.univ.filter fun σ => ∃ a, average (f X z a ∘ σ) ≤ average (f X z a) - δ
  have hB (X : Face (k - 1) (Fin N)) (z : Fin N) (hz : z ∉ X.val) :
      3 * k * (B X z).card ≤ Fintype.card (Fin t → C X) := by
    exact bad_sample_card_mul_le_budget (f X z) (hf X z) (by omega) ht hδ
      (hcard X z hz) hbudget
  obtain ⟨M, hM, havoid⟩ := hN₀ N hN (fun X => Fin t → C X) B hB
  have hselect (X : Face (k - 1) (Fin N)) :
      ∃ σ : Fin t → C X,
        X.val ⊆ M → ∀ z ∈ M, z ∉ X.val →
          ∀ a, average (f X z a) - δ < average (f X z a ∘ σ) := by
    by_cases hXM : X.val ⊆ M
    · obtain ⟨σ, hσ⟩ := havoid X hXM
      refine ⟨σ, ?_⟩
      intro _ z hzM hzX a
      by_contra hlt
      apply hσ z hzM hzX
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, le_of_not_gt hlt⟩⟩
    · refine ⟨fun _ => Classical.choice (inferInstance : Nonempty (C X)), ?_⟩
      intro hXM'
      exact (hXM hXM').elim
  exact ⟨M, hM, fun X => (hselect X).choose, fun X => (hselect X).choose_spec⟩

/-- Choose the sample length using only `k`, `r`, and `δ`, then obtain
any requested number of surviving indices. -/
theorem exists_simultaneous_samples {k r : ℕ} (hk : 3 ≤ k) (hr : 0 < r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧ ∀ m, k ≤ m →
      ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
        ∀ (C : Face (k - 1) (Fin N) → Type u)
          [∀ X, Fintype (C X)] [∀ X, Nonempty (C X)]
          (A : Face (k - 1) (Fin N) → Fin N → Type v)
          [∀ X z, Fintype (A X z)]
          (f : ∀ X z, A X z → C X → ℝ),
          (∀ X z a c, f X z a c ∈ Set.Icc (0 : ℝ) 1) →
          (∀ X z, z ∉ X.val → Fintype.card (A X z) ≤ r ^ (k - 1)) →
          ∃ M : Finset (Fin N), M.card = m ∧
            ∃ σ : ∀ X, Fin t → C X,
              ∀ X, X.val ⊆ M → ∀ z ∈ M, z ∉ X.val →
                ∀ a, average (f X z a) - δ < average (f X z a ∘ σ X) := by
  obtain ⟨t, ht, hbudget⟩ := exists_sample_length (by omega : 0 < k) hr hδ
  exact ⟨t, ht, fun m hkm => exists_simultaneous_samples_of_budget hk hkm ht hδ.le hbudget⟩

/-- A convenient fixed-profile version: every profile is a vector of
`k-1` round labels, each with `r` possible values. -/
theorem exists_simultaneous_round_samples {k r : ℕ} (hk : 3 ≤ k) (hr : 0 < r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧ ∀ m, k ≤ m →
      ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
        ∀ (C : Face (k - 1) (Fin N) → Type u)
          [∀ X, Fintype (C X)] [∀ X, Nonempty (C X)]
          (f : ∀ X, Fin N → (Fin (k - 1) → Fin r) → C X → ℝ),
          (∀ X z a c, f X z a c ∈ Set.Icc (0 : ℝ) 1) →
          ∃ M : Finset (Fin N), M.card = m ∧
            ∃ σ : ∀ X, Fin t → C X,
              ∀ X, X.val ⊆ M → ∀ z ∈ M, z ∉ X.val →
                ∀ a, average (f X z a) - δ < average (f X z a ∘ σ X) := by
  obtain ⟨t, ht, hbound⟩ := exists_simultaneous_samples hk hr hδ
  refine ⟨t, ht, ?_⟩
  intro m hkm
  obtain ⟨N₀, hN₀⟩ := hbound m hkm
  refine ⟨N₀, ?_⟩
  intro N hN C _ _ f hf
  exact hN₀ N hN C (fun _ _ => Fin (k - 1) → Fin r) f hf (by
    intro X z hz
    simp only [Fintype.card_fun, Fintype.card_fin, le_refl])

/-- One simultaneous sampling round inside an arbitrary sufficiently
large finite set of ambient indices. -/
theorem exists_simultaneous_samples_subset_of_budget {k m r t : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (ht : 0 < t) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbudget : (r : ℝ) ^ (k - 1) * Real.exp (-2 * δ ^ 2 * t) ≤
      1 / (3 * (k : ℝ))) :
    ∃ N₀ : ℕ, ∀ (I : Type v) [LinearOrder I] (Q : Finset I), N₀ ≤ Q.card →
      ∀ (C : Face (k - 1) I → Type u)
        [∀ X, Fintype (C X)] [∀ X, Nonempty (C X)]
        (A : Face (k - 1) I → I → Type w)
        [∀ X z, Fintype (A X z)] (f : ∀ X z, A X z → C X → ℝ),
        (∀ X z a c, f X z a c ∈ Set.Icc (0 : ℝ) 1) →
        (∀ X z, z ∉ X.val → Fintype.card (A X z) ≤ r ^ (k - 1)) →
        ∃ M : Finset I, M ⊆ Q ∧ M.card = m ∧
          ∃ σ : ∀ X, Fin t → C X,
            ∀ X, X.val ⊆ M → ∀ z ∈ M, z ∉ X.val →
              ∀ a, average (f X z a) - δ < average (f X z a ∘ σ X) := by
  classical
  obtain ⟨N₀, hN₀⟩ := BadSets.exists_avoiding_subset k m hk hkm
  refine ⟨N₀, ?_⟩
  intro I _ Q hQ C _ _ A _ f hf hcard
  let B (X : Face (k - 1) I) (z : I) : Finset (Fin t → C X) :=
    Finset.univ.filter fun σ => ∃ a, average (f X z a ∘ σ) ≤ average (f X z a) - δ
  have hB (X : Face (k - 1) I) (z : I) (hz : z ∉ X.val) :
      3 * k * (B X z).card ≤ Fintype.card (Fin t → C X) := by
    exact bad_sample_card_mul_le_budget (f X z) (hf X z) (by omega) ht hδ
      (hcard X z hz) hbudget
  obtain ⟨M, hMQ, hM, havoid⟩ := hN₀ I Q hQ (fun X => Fin t → C X) B hB
  have hselect (X : Face (k - 1) I) :
      ∃ σ : Fin t → C X,
        X.val ⊆ M → ∀ z ∈ M, z ∉ X.val →
          ∀ a, average (f X z a) - δ < average (f X z a ∘ σ) := by
    by_cases hXM : X.val ⊆ M
    · obtain ⟨σ, hσ⟩ := havoid X hXM
      refine ⟨σ, ?_⟩
      intro _ z hzM hzX a
      by_contra hlt
      apply hσ z hzM hzX
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, le_of_not_gt hlt⟩⟩
    · refine ⟨fun _ => Classical.choice (inferInstance : Nonempty (C X)), ?_⟩
      intro hXM'
      exact (hXM hXM').elim
  exact ⟨M, hMQ, hM, fun X => (hselect X).choose, fun X => (hselect X).choose_spec⟩

/-- Ambient-subset form with a sample length independent of the number
of surviving indices.  Classes and samples keep their ambient labels. -/
theorem exists_simultaneous_samples_subset {k r : ℕ} (hk : 3 ≤ k) (hr : 0 < r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧ ∀ m, k ≤ m →
      ∃ N₀ : ℕ, ∀ (I : Type v) [LinearOrder I] (Q : Finset I), N₀ ≤ Q.card →
        ∀ (C : Face (k - 1) I → Type u)
          [∀ X, Fintype (C X)] [∀ X, Nonempty (C X)]
          (A : Face (k - 1) I → I → Type w)
          [∀ X z, Fintype (A X z)] (f : ∀ X z, A X z → C X → ℝ),
          (∀ X z a c, f X z a c ∈ Set.Icc (0 : ℝ) 1) →
          (∀ X z, z ∉ X.val → Fintype.card (A X z) ≤ r ^ (k - 1)) →
          ∃ M : Finset I, M ⊆ Q ∧ M.card = m ∧
            ∃ σ : ∀ X, Fin t → C X,
              ∀ X, X.val ⊆ M → ∀ z ∈ M, z ∉ X.val →
                ∀ a, average (f X z a) - δ < average (f X z a ∘ σ X) := by
  obtain ⟨t, ht, hbudget⟩ := exists_sample_length (by omega : 0 < k) hr hδ
  exact ⟨t, ht, fun m hkm =>
    exists_simultaneous_samples_subset_of_budget hk hkm ht hδ.le hbudget⟩

end SingletonTransfer.Reduced.Sampling
