module

public import SingletonTransfer.Ramsey.FiniteSets
public import SingletonTransfer.Palette.Lagrangian
public import Mathlib.Order.Fin.Basic

/-!
# Homogeneous palettes in finite reduced systems

When all face classes have the same labelled color set, each constituent is a
palette on that set. Finite Ramsey theory selects an increasing set of indices
on which all constituents are one palette. Every constituent density bound is
retained, so the selected palette's Lagrangian is at least that density.
-/

@[expose] public section

namespace SingletonTransfer.ReducedConstituents

universe u v

variable {k m n s : ℕ} {I : Type u} {J : Type v}

/-- The usual edge density of a palette on `s` labelled colors. -/
noncomputable def uniformValue (P : Palette k (Fin s)) : ℝ :=
  (P.tuples.card : ℝ) / (s : ℝ) ^ k

/-- Every constituent has at least the prescribed fraction of all tuples. -/
def UniformDense (R : Face k I → Palette k (Fin s)) (d : ℝ) : Prop :=
  ∀ e, d * (s : ℝ) ^ k ≤ ((R e).tuples.card : ℝ)

theorem UniformDense.restrict {R : Face k I → Palette k (Fin s)} {d : ℝ}
    (hR : UniformDense R d) (f : J ↪ I) :
    UniformDense (fun e => R (Face.map f e)) d :=
  fun e => hR (Face.map f e)

/-- There are exactly `2^(s^k)` possible labelled constituent relations. -/
theorem palette_color_count (k s : ℕ) :
    Fintype.card (Finset (Fin k → Fin s)) = 2 ^ (s ^ k) := by
  simp

theorem uniformValue_eq_weightedValue (P : Palette k (Fin s)) :
    uniformValue P = Palette.weightedValue P (fun _ => 1 / (s : ℝ)) := by
  simp [uniformValue, Palette.weightedValue, div_eq_mul_inv]

theorem uniformValue_le_lagrangian (P : Palette k (Fin s)) (hs : 0 < s) :
    uniformValue P ≤ Palette.lagrangian P := by
  rw [uniformValue_eq_weightedValue]
  apply Palette.weightedValue_le_lagrangian
  refine ⟨fun _ => by positivity, ?_⟩
  simp [Nat.ne_of_gt hs]

/-- The density of a homogeneous palette can be read from any target edge.
The condition `k ≤ m` supplies such an edge. -/
theorem homogeneous_uniformValue_lower {R : Face k I → Palette k (Fin s)}
    {d : ℝ} (hR : UniformDense R d) (f : Fin m ↪ I)
    (P : Palette k (Fin s)) (hP : ∀ e, R (Face.map f e) = P)
    (hk : k ≤ m) (hs : 0 < s) : d ≤ uniformValue P := by
  obtain ⟨a, _, ha⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset (Fin m)).card by simpa using hk)
  let e : Face k (Fin m) := ⟨a, ha⟩
  have h := hR (Face.map f e)
  rw [hP e] at h
  exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hs) k)).mpr h

/-- Ordinary finite Ramsey theory, with constituent relations as colors. -/
theorem exists_homogeneous (k m s : ℕ) :
    ∃ n : ℕ, ∀ R : Face k (Fin n) → Palette k (Fin s),
      ∃ f : Fin m ↪o Fin n, ∃ P : Palette k (Fin s),
        ∀ e, R (Face.map f.toEmbedding e) = P := by
  obtain ⟨n, hn⟩ := Ramsey.exists_mono_faces k m (Finset (Fin k → Fin s))
  refine ⟨n, ?_⟩
  intro R
  obtain ⟨f, a, ha⟩ := hn (fun e => (R e).tuples)
  refine ⟨f, ⟨a⟩, ?_⟩
  intro e
  exact congrArg Palette.mk (ha e)

/-- The same Ramsey conclusion is valid at every larger index size. -/
theorem exists_homogeneous_threshold (k m s : ℕ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ R : Face k (Fin n) → Palette k (Fin s),
      ∃ f : Fin m ↪o Fin n, ∃ P : Palette k (Fin s),
        ∀ e, R (Face.map f.toEmbedding e) = P := by
  obtain ⟨n₀, hn₀⟩ := exists_homogeneous k m s
  refine ⟨n₀, ?_⟩
  intro n hn R
  let g := Fin.castLEOrderEmb hn
  obtain ⟨f, P, hP⟩ := hn₀ (fun e => R (Face.map g.toEmbedding e))
  refine ⟨f.trans g, P, ?_⟩
  intro e
  exact (Face.map_comp f.toEmbedding g.toEmbedding e ▸ hP e)

/-- Homogenization preserves the common constituent density and hence gives
the same lower bound for the resulting palette's Lagrangian. -/
theorem exists_homogeneous_dense (k m s : ℕ) (hk : k ≤ m) (hs : 0 < s) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ R : Face k (Fin n) → Palette k (Fin s),
      ∀ d : ℝ, UniformDense R d →
      ∃ f : Fin m ↪o Fin n, ∃ P : Palette k (Fin s),
        (∀ e, R (Face.map f.toEmbedding e) = P) ∧
        d ≤ uniformValue P ∧ d ≤ Palette.lagrangian P := by
  obtain ⟨n₀, hn₀⟩ := exists_homogeneous_threshold k m s
  refine ⟨n₀, ?_⟩
  intro n hn R d hR
  obtain ⟨f, P, hP⟩ := hn₀ n hn R
  have hd := homogeneous_uniformValue_lower hR f.toEmbedding P hP hk hs
  exact ⟨f, P, hP, hd, hd.trans (uniformValue_le_lagrangian P hs)⟩

end SingletonTransfer.ReducedConstituents
