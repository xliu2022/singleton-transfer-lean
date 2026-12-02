module

public import SingletonTransfer.Cherry.K5HoleCleaning
public import SingletonTransfer.Cherry.K5CleaningSample
public import SingletonTransfer.Cherry.K5HoleHomogeneity
public import SingletonTransfer.Cherry.K5OrderedCoordinates

/-!
# Actual bicolourization after cleaning two holes

Two wide, essentially disjoint pair sets with few bad cherries yield an
actual finite uniform pair system. Its colouring has both colours on
every pair, every edge is nonmonochromatic, and its monochromatic
completion density exceeds `1/3 + ε/8`. An explicit pairwise pullback
preserves five-clique freeness.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry

open WeightedKernel K5Averaging K5Sampling Reduced.Sampling

universe u v w
attribute [local instance] Classical.propDecidable

namespace PairSystem

variable {I : Type u} {X : Type v} {Y : Type w}

def holePairPullback (A : PairSystem I X) (σ : I → I → Y → X)
    (hσ : ∀ i j a, σ i j a = σ j i a) : PairSystem I Y where
  Edge i j k a b c := A.Edge i j k (σ i j a) (σ i k b) (σ j k c)
  swap i j k a b c := by rw [hσ i j a]; exact A.swap i j k _ _ _
  cycle i j k a b c := by rw [hσ j i a, hσ k i b]; exact A.cycle i j k _ _ _

theorem holePairPullback_free {A : PairSystem I X} (hfree : A.FreeFive)
    (σ : I → I → Y → X) (hσ : ∀ i j a, σ i j a = σ j i a) :
    (A.holePairPullback σ hσ).FreeFive := by
  rintro ⟨w⟩
  exact hfree ⟨⟨w.index, fun i j => σ (w.index i) (w.index j) (w.colour i j), w.edge⟩⟩

def cleaningTriple (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ I :=
  ⟨![i,j,k], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩

def cleaningPairFaces [DecidableEq I] (f : Fin 3 ↪ I) : Fin 3 ↪ Face 2 I := by
  have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
  let p := indexPair (f 0) (f 1) h01
  let q := indexPair (f 0) (f 2) h02
  let r := indexPair (f 1) (f 2) h12
  have hpq : p ≠ q := indexPair_ne_left _ _ _ h01 h02 h12
  have hpr : p ≠ r := by
    dsimp [p, r]
    rw [indexPair_swap (f 0) (f 1) h01]
    exact indexPair_ne_left _ _ _ h01.symm h12 h02
  have hqr : q ≠ r := by
    dsimp [q, r]
    rw [indexPair_swap (f 0) (f 2) h02, indexPair_swap (f 1) (f 2) h12]
    exact indexPair_ne_left _ _ _ h02.symm h12.symm h01
  exact ⟨![p,q,r], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩

@[simp] theorem cleaningPairFaces_zero [DecidableEq I] (f : Fin 3 ↪ I) :
    cleaningPairFaces f 0 = indexPair (f 0) (f 1) (f.injective.ne (by decide)) := rfl

@[simp] theorem cleaningPairFaces_one [DecidableEq I] (f : Fin 3 ↪ I) :
    cleaningPairFaces f 1 = indexPair (f 0) (f 2) (f.injective.ne (by decide)) := rfl

@[simp] theorem cleaningPairFaces_two [DecidableEq I] (f : Fin 3 ↪ I) :
    cleaningPairFaces f 2 = indexPair (f 1) (f 2) (f.injective.ne (by decide)) := rfl

theorem average_truthValue_eq_event {ℓ : ℕ} (P : Fin ℓ → Prop) :
    average (fun a => truthValue (P a)) = event (uniformFinWeight ℓ) P := by
  rw [average_eq_mean, event_eq_mean_truthValue]
  apply congrArg (fun ν : Fin ℓ → ℝ => mean ν (fun a => truthValue (P a)))
  funext a
  simp only [Reduced.Sampling.uniformWeight, WeightedKernel.uniformFinWeight, Fintype.card_fin]

/-- The sample size and the permitted bad-cherry mass are chosen before
the alphabet, its probability law, or the pair system. -/
theorem exists_clean_bicoloured_pair_system (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∃ error : ℝ, 0 < error ∧
      ∀ (X : Type v) [Fintype X] (A : PairSystem (Fin t) X) (μ : X → ℝ),
      Palette.IsProbabilityWeight μ → ∀ (Φ Ψ : PairSet (Fin t) X),
      A.CompletionDense μ (1 / 3 + ε) → A.FreeFive →
      HasWidth μ Finset.univ Φ (1 / 3 + ε) → HasWidth μ Finset.univ Ψ (1 / 3 + ε) →
      DisjointAt μ Finset.univ Φ Ψ ε →
      A.FewBadCherries μ Finset.univ Φ Ψ (ε / 12) error →
      ∃ B : PairSystem (Fin t) (Fin ℓ), ∃ colour : Colouring (Fin t) (Fin ℓ),
        B.Bicoloured (uniformFinWeight ℓ) colour ∧
        B.MonochromaticCompletionDense (uniformFinWeight ℓ) colour (1 / 3 + ε / 8) ∧
        B.FreeFive := by
  let δ := min (ε / 8) (1 / 6)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨ℓ, hℓ, τ, hτ, hbudget⟩ := exists_completion_sample_parameters
    (Fintype.card (Face 2 (Fin t))) (Fintype.card (Fin 3 ↪ Fin t)) hδ
  refine ⟨ℓ, hℓ, τ / 3, by positivity, ?_⟩
  intro X instFinite A μ hμ Φ Ψ hdense hfree hΦ hΨ hdisj hfew
  let C := cleanedClasses Φ Ψ
  let ν : Face 2 (Fin t) → X → ℝ := fun p => conditionedOn μ (C.faceSet p)
  let col : Face 2 (Fin t) → X → Bool := fun p x => decide (x ∈ Φ.faceSet p)
  let D := A.withoutMonochromatic (cleaningColour Φ) (cleaningColour_symmetric Φ)
  let e : (Fin 3 ↪ Fin t) → Fin 3 ↪ Face 2 (Fin t) := cleaningPairFaces
  let R (f : Fin 3 ↪ Fin t) (a b c : X) : Prop := D.Edge (f 0) (f 1) (f 2) a b c
  let bad (f : Fin 3 ↪ Fin t) (a b : X) : Prop :=
    a ∉ C (f 0) (f 1) ∨ b ∉ C (f 0) (f 2) ∨ A.BadCherry μ Φ Ψ (ε / 12) (f 0) (f 1) (f 2) a b
  have hνpair (i j : Fin t) (hij : i ≠ j) :
      ν (indexPair i j hij) = conditionedOn μ (C i j) := by
    dsimp only [ν]
    rw [C.faceSet_eq _ i j (by ext x; simp [indexPair])]
  have hcolpair (i j : Fin t) (hij : i ≠ j) (x : X) :
      col (indexPair i j hij) x = cleaningColour Φ i j x := by
    dsimp only [col, cleaningColour]
    rw [Φ.faceSet_eq _ i j (by ext x; simp [indexPair])]
    by_cases hx : x ∈ Φ i j <;> simp [hx]
  have hmass (i j : Fin t) (hij : i ≠ j) : 2 / 3 < mass μ (C i j) :=
    cleaned_mass_lower μ (Φ i j) (Ψ i j)
      (hΦ i (Finset.mem_univ _) j (Finset.mem_univ _) hij)
      (hΨ i (Finset.mem_univ _) j (Finset.mem_univ _) hij)
      (hdisj i (Finset.mem_univ _) j (Finset.mem_univ _) hij)
  have hν (p : Face 2 (Fin t)) : Palette.IsProbabilityWeight (ν p) := by
    apply isProbabilityWeight_conditionedOn hμ.1
    exact lt_trans (by norm_num) (hmass (pairEndpoints p).1 (pairEndpoints p).2 (pairEndpoints_spec p).1)
  have hcol (p : Face 2 (Fin t)) (c : Bool) : δ ≤ event (ν p) (fun x => col p x = c) := by
    let i := (pairEndpoints p).1
    let j := (pairEndpoints p).2
    have hij : i ≠ j := (pairEndpoints_spec p).1
    have h := cleaned_colour_mass_lower hμ Φ Ψ i j
      (hΦ i (Finset.mem_univ _) j (Finset.mem_univ _) hij)
      (hΨ i (Finset.mem_univ _) j (Finset.mem_univ _) hij)
      (hdisj i (Finset.mem_univ _) j (Finset.mem_univ _) hij) c
    have hδthird : δ ≤ (1 / 3 : ℝ) := (min_le_right _ _).trans (by norm_num)
    have hpoint (x : X) : col p x = cleaningColour Φ i j x := by
      dsimp only [col, cleaningColour]
      rw [Φ.faceSet_eq p i j (pairEndpoints_spec p).2]
      by_cases hx : x ∈ Φ i j <;> simp [hx]
    simp_rw [hpoint]
    exact hδthird.trans h.le
  have hbad (f : Fin 3 ↪ Fin t) :
      mean (ν (e f 0)) (fun a => event (ν (e f 1)) (bad f a)) ≤ τ := by
    have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
    have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
    have h := conditioned_bad_cherry_le hμ (C (f 0) (f 1)) (C (f 0) (f 2))
      (hmass _ _ h01).le (hmass _ _ h02).le (A.BadCherry μ Φ Ψ (ε / 12) (f 0) (f 1) (f 2))
      (hfew (f 0) (Finset.mem_univ _) (f 1) (Finset.mem_univ _) (f 2) (Finset.mem_univ _)
        h01 h02 h12)
    have hh : 3 * (τ / 3) = τ := by ring
    rw [hh] at h
    simpa only [e, cleaningPairFaces_zero, cleaningPairFaces_one, hνpair, bad] using h
  have hdegree (f : Fin 3 ↪ Fin t) (a b : X) (hb : ¬ bad f a b)
      (hc : col (e f 0) a = col (e f 1) b) :
      1 / 3 + ε / 4 ≤ event (ν (e f 2)) (R f a b) := by
    have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
    have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
    have ha : a ∈ C (f 0) (f 1) := by by_contra h; exact hb (Or.inl h)
    have hb' : b ∈ C (f 0) (f 2) := by by_contra h; exact hb (Or.inr (Or.inl h))
    have hav : ¬ A.BadCherry μ Φ Ψ (ε / 12) (f 0) (f 1) (f 2) a b :=
      fun h => hb (Or.inr (Or.inr h))
    have hc' : cleaningColour Φ (f 0) (f 1) a = cleaningColour Φ (f 0) (f 2) b := by
      simpa only [e, cleaningPairFaces_zero, cleaningPairFaces_one, hcolpair] using hc
    have h := A.cleaned_monochromatic_completion hμ Φ Ψ hε hdense h01 h02 h12
      (hΦ (f 1) (Finset.mem_univ _) (f 2) (Finset.mem_univ _) h12)
      (hΨ (f 1) (Finset.mem_univ _) (f 2) (Finset.mem_univ _) h12)
      (hdisj (f 1) (Finset.mem_univ _) (f 2) (Finset.mem_univ _) h12) ha hb' hav hc'
    simpa only [e, cleaningPairFaces_two, hνpair, R, D, C] using h
  obtain ⟨ω, hcolours, hrows⟩ := exists_clean_completion_sample hℓ ν hν col e R bad
    hδ hcol hbad hdegree hbudget
  obtain ⟨x₀, _⟩ := exists_of_event_pos
    (show 0 < event μ (fun _ => True) by simp [event, mean_const hμ])
  let σ : Fin t → Fin t → Fin ℓ → X := fun i j a => pairSection (fun p => ω p a) x₀ i j
  have hσsym (i j : Fin t) (a : Fin ℓ) : σ i j a = σ j i a :=
    pairSection_symmetric (fun p => ω p a) x₀ i j
  have hσ (i j : Fin t) (hij : i ≠ j) (a : Fin ℓ) :
      σ i j a = ω (indexPair i j hij) a := by
    have hp : @indexPair (Fin t) (fun a b => Classical.propDecidable (a = b)) i j hij =
        indexPair i j hij := by
      apply Subtype.ext
      ext x
      simp only [indexPair, Finset.mem_insert, Finset.mem_singleton]
    have h := pairSection_apply (fun p => ω p a) x₀ i j hij
    rw [hp] at h
    exact h
  let B := D.holePairPullback σ hσsym
  let colour : Colouring (Fin t) (Fin ℓ) := fun i j a => cleaningColour Φ i j (σ i j a)
  refine ⟨B, colour, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i j a
      dsimp only [colour]
      rw [hσsym i j a, cleaningColour_symmetric Φ i j]
    · intro i j hij c
      rw [← average_truthValue_eq_event]
      have h := hcolours (indexPair i j hij) c
      simpa only [colour, hσ i j hij, hcolpair] using h
    · intro i j k hij hik hjk a b c he
      exact he.2
  · intro i j k hij hik hjk a b hab
    let f := cleaningTriple i j k hij hik hjk
    have hc : col (e f 0) (ω (e f 0) a) = col (e f 1) (ω (e f 1) b) := by
      change col (indexPair i j hij) (ω (indexPair i j hij) a) =
        col (indexPair i k hik) (ω (indexPair i k hik) b)
      rw [hcolpair, hcolpair]
      simpa only [colour, hσ i j hij, hσ i k hik] using hab
    have hd := (hrows f a b).2 hc
    have he (c : Fin ℓ) : R f (ω (e f 0) a) (ω (e f 1) b) (ω (e f 2) c) ↔
        B.Edge i j k a b c := by
      change D.Edge i j k (ω (indexPair i j hij) a) (ω (indexPair i k hik) b)
        (ω (indexPair j k hjk) c) ↔ D.Edge i j k (σ i j a) (σ i k b) (σ j k c)
      rw [hσ i j hij, hσ i k hik, hσ j k hjk]
    simp_rw [he] at hd
    rw [average_truthValue_eq_event] at hd
    have hδle : δ ≤ ε / 8 := min_le_left _ _
    linarith
  · exact holePairPullback_free (withoutMonochromatic_free hfree (cleaningColour Φ)
      (cleaningColour_symmetric Φ)) σ hσsym

end PairSystem
end SingletonTransfer.Cherry
