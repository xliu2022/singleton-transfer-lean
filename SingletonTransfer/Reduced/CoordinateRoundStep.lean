module

public import SingletonTransfer.Reduced.CoordinateRoundAdvance
public import SingletonTransfer.Reduced.BadSets

/-!
# Simultaneous coordinate-degree sampling on a large index subset

The actual local bad samples satisfy the one-ninth bound. The finite
bad-set avoidance theorem chooses one sample in every pair class while
retaining any prescribed number of indices. No sample size depends on that
requested index count.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

open Reduced.Sampling Reduced.Rounds

universe u
variable {r t : ℕ} {I : Type u} [LinearOrder I]

attribute [local instance] Classical.propDecidable

def coordinateSampleTransport {n n' : ℕ} (h : n = n') :
    (Fin t → Fin n) ≃ (Fin t → Fin n') :=
  Equiv.piCongrRight (fun _ : Fin t => (Fin.castOrderIso h).toEquiv)

@[simp] theorem coordinateSampleTransport_apply {n n' : ℕ} (h : n = n')
    (S : Fin t → Fin n) : coordinateSampleTransport h S = fun i => Fin.cast h (S i) := rfl

def coordinateExtensionBad (R : ReducedGraph 3 I) (σ : R.RoundSamples t)
    (r j : ℕ) (d δ η : ℝ) (Q : Finset I) (X : Face 2 I) (z : I) :
    Finset (Fin t → Fin (R.size X)) :=
  if hz : z ∉ X.val then
    let e := extensionFace (by decide : 0 < 3) X z hz
    let h := extensionPosition (by decide : 0 < 3) X z hz
    if e.val ⊆ Q then
      (Finset.univ.filter (fun S : Fin t → Fin (R.size (KGraph.faceTuple e.val e.property h)) =>
        ¬ R.LocalCoordinateRoundGood σ r j d δ η e h S)).map
          (coordinateSampleTransport (congrArg R.size
            (faceTuple_extensionPosition (by decide : 0 < 3) X z hz))).toEmbedding
    else ∅
  else ∅

theorem coordinateExtensionBad_card_le (R : ReducedGraph 3 I)
    (σ : R.RoundSamples t) (ht : 0 < t) {j : ℕ} (hjr : j ≤ r)
    {d δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hbudget : coordinateSamplingBudget r t δ η) (Q : Finset I)
    (hprior : R.CoordinateRoundInvariant σ d δ η j Q) (X : Face 2 I) (z : I) :
    9 * (R.coordinateExtensionBad σ r j d δ η Q X z).card ≤
      Fintype.card (Fin t → Fin (R.size X)) := by
  unfold coordinateExtensionBad
  split
  · rename_i hz
    dsimp only
    split
    · rename_i hsub
      rw [Finset.card_map]
      have h := R.localCoordinateRoundGood_bad_card_le σ ht hjr hδ hη hbudget
        (extensionFace (by decide) X z hz) (extensionPosition (by decide) X z hz)
        (fun ν hν hzero => (hprior _ hsub ν hν).1 _ hzero)
      simpa only [faceTuple_extensionPosition] using h
    · simp only [Finset.card_empty, Nat.mul_zero, Nat.zero_le]
  · simp only [Finset.card_empty, Nat.mul_zero, Nat.zero_le]

private theorem localCoordinateRoundGood_cast (R : ReducedGraph 3 I)
    (σ : R.RoundSamples t) (r j : ℕ) (d δ η : ℝ)
    (e e' : Face 3 I) (h h' : Fin 3) (he : e' = e) (hh : h' = h)
    (hf : KGraph.faceTuple e'.val e'.property h' = KGraph.faceTuple e.val e.property h)
    (S : Fin t → Fin (R.size (KGraph.faceTuple e.val e.property h))) :
    R.LocalCoordinateRoundGood σ r j d δ η e' h'
      (fun a => Fin.cast (congrArg R.size hf.symm) (S a)) ↔
      R.LocalCoordinateRoundGood σ r j d δ η e h S := by
  cases he
  cases hh
  rfl

/-- Avoiding the face-extension bad set gives the required local condition
on the corresponding actual constituent and its actual class sample. -/
theorem localCoordinateRoundGood_of_avoids (R : ReducedGraph 3 I)
    (σ : R.RoundSamples t) (r j : ℕ) (d δ η : ℝ) (Q : Finset I)
    (S : ∀ X, Fin t → Fin (R.size X)) (e : Face 3 I) (he : e.val ⊆ Q) (h : Fin 3)
    (havoid : S (KGraph.faceTuple e.val e.property h) ∉
      R.coordinateExtensionBad σ r j d δ η Q (KGraph.faceTuple e.val e.property h)
        (e.val.orderEmbOfFin e.property h)) :
    R.LocalCoordinateRoundGood σ r j d δ η e h
      (S (KGraph.faceTuple e.val e.property h)) := by
  let X := KGraph.faceTuple e.val e.property h
  let z := e.val.orderEmbOfFin e.property h
  have hz : z ∉ X.val := deletedVertex_not_mem_face e h
  let e' := extensionFace (by decide : 0 < 3) X z hz
  let h' := extensionPosition (by decide : 0 < 3) X z hz
  have he' : e' = e := extensionFace_faceTuple (by decide) e h
  have hh' : h' = h := extensionPosition_faceTuple (by decide) e h
  have hface : KGraph.faceTuple e'.val e'.property h' = X :=
    faceTuple_extensionPosition (by decide) X z hz
  let E := coordinateSampleTransport (t := t) (congrArg R.size hface)
  have hsub : e'.val ⊆ Q := he' ▸ he
  have hlocal : R.LocalCoordinateRoundGood σ r j d δ η e' h' (E.symm (S X)) := by
    by_contra hbad
    apply havoid
    change S X ∈ R.coordinateExtensionBad σ r j d δ η Q X z
    unfold coordinateExtensionBad
    simp only [dite_eq_left hz]
    change S X ∈ if e'.val ⊆ Q then
      (Finset.univ.filter (fun T => ¬ R.LocalCoordinateRoundGood σ r j d δ η e' h' T)).map
        E.toEmbedding else ∅
    rw [ite_eq_left hsub]
    exact Finset.mem_map.mpr ⟨E.symm (S X), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩,
      E.apply_symm_apply _⟩
  apply (localCoordinateRoundGood_cast R σ r j d δ η e e' h h' he' hh' hface (S X)).mp
  exact hlocal

/-- One actual round advances the invariant on any requested number of
indices; only the ambient index threshold changes with that request. -/
theorem exists_coordinate_round_step_subset (ht : 0 < t) {δ η : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 < η) (hbudget : coordinateSamplingBudget r t δ η)
    (m : ℕ) (hm : 3 ≤ m) :
    ∃ N₀ : ℕ, ∀ (I : Type u) [LinearOrder I] (Q : Finset I), N₀ ≤ Q.card →
      ∀ (R : ReducedGraph 3 I) (σ : R.RoundSamples t) (j : ℕ), j ≤ r →
        ∀ d : ℝ, R.CoordinateRoundInvariant σ d δ η j Q →
          ∃ M : Finset I, M ⊆ Q ∧ M.card = m ∧
            ∃ S : ∀ X, Fin t → Fin (R.size X),
              R.CoordinateRoundInvariant (Function.update σ j S) d δ η (j + 1) M := by
  obtain ⟨N₀, hN₀⟩ := BadSets.exists_avoiding_subset 3 m (by decide) hm
  refine ⟨N₀, ?_⟩
  intro I _ Q hQ R σ j hj d hprior
  let : ∀ X : Face 2 I, Nonempty (Fin (R.size X)) := fun X => ⟨⟨0, R.size_pos X⟩⟩
  let B := R.coordinateExtensionBad σ r j d δ η Q
  have hB (X : Face 2 I) (z : I) (_hz : z ∉ X.val) :
      3 * 3 * (B X z).card ≤ Fintype.card (Fin t → Fin (R.size X)) := by
    exact R.coordinateExtensionBad_card_le σ ht hj hδ hη hbudget Q hprior X z
  obtain ⟨M, hMQ, hM, havoid⟩ := hN₀ I Q hQ
    (fun X => Fin t → Fin (R.size X)) B hB
  have hchoose (X : Face 2 I) : ∃ S : Fin t → Fin (R.size X),
      X.val ⊆ M → ∀ z ∈ M, z ∉ X.val → S ∉ B X z := by
    by_cases hXM : X.val ⊆ M
    · obtain ⟨S, hS⟩ := havoid X hXM
      exact ⟨S, fun _ => hS⟩
    · exact ⟨fun _ => ⟨0, R.size_pos X⟩, fun h => (hXM h).elim⟩
  let S : ∀ X, Fin t → Fin (R.size X) := fun X => (hchoose X).choose
  refine ⟨M, hMQ, hM, S, ?_⟩
  apply R.coordinateRoundInvariant_advance σ ht hj S hδ hη.le (hprior.mono hMQ)
  intro e he h
  apply R.localCoordinateRoundGood_of_avoids σ r j d δ η Q S e (he.trans hMQ) h
  exact (hchoose (KGraph.faceTuple e.val e.property h)).choose_spec
    ((KGraph.faceTuple_subset e.val e.property h).trans he)
    (e.val.orderEmbOfFin e.property h) (he (e.val.orderEmbOfFin_mem e.property h))
    (deletedVertex_not_mem_face e h)

end SingletonTransfer.ReducedGraph
