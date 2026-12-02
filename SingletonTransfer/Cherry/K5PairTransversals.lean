module

public import SingletonTransfer.Cherry.K5OrderedCoordinates

/-!
# Inhabited transversals avoiding every prescribed rare cherry

The sampling theorem uses deletion coordinates on faces. This file
translates it to the ordered ij, ik, jk convention and produces actual
symmetric pair functions. Avoidance holds for all three centres of each
triple and for every combination of the three transversals.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open WeightedKernel K5Averaging K5Sampling

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} [LinearOrder I] {X : Type v}

def orderedFaceRelation (B : I → I → I → X → X → X → Prop)
    (e : Face 3 I) (x : Fin 3 → X) : Prop :=
  let f := e.val.orderEmbOfFin e.property
  B (f 0) (f 1) (f 2) (x 2) (x 1) (x 0)

theorem orderedFaceRelation_indexTriple
    (B : I → I → I → X → X → X → Prop) (i j k : I)
    (hij : i < j) (hjk : j < k) (x : Fin 3 → X) :
    orderedFaceRelation B (indexTriple i j k hij.ne (hij.trans hjk).ne hjk.ne) x ↔
      B i j k (x 2) (x 1) (x 0) := by
  unfold orderedFaceRelation
  rw [orderedTriple_enum i j k hij hjk]
  rfl

def orderedFaceBad (bad : I → I → I → X → X → Prop)
    (e : Face 3 I) : Fin 3 → Fin 3 → X → X → Prop :=
  let f := e.val.orderEmbOfFin e.property
  ![![fun _ _ => False, bad (f 2) (f 1) (f 0), bad (f 1) (f 2) (f 0)],
    ![bad (f 2) (f 0) (f 1), fun _ _ => False, bad (f 0) (f 2) (f 1)],
    ![bad (f 1) (f 0) (f 2), bad (f 0) (f 1) (f 2), fun _ _ => False]]

theorem orderedFaceBad_event_le [Fintype X] (μ : X → ℝ)
    (bad : I → I → I → X → X → Prop) {τ : ℝ}
    (hbad : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      mean μ (fun x => event μ (bad i j k x)) ≤ τ)
    (e : Face 3 I) (a b : Fin 3) (hab : a ≠ b) :
    mean μ (fun x => event μ (orderedFaceBad bad e a b x)) ≤ τ := by
  let f := e.val.orderEmbOfFin e.property
  have h01 : f 0 ≠ f 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (f.injective h)
  have h02 : f 0 ≠ f 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (f.injective h)
  have h12 : f 1 ≠ f 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (f.injective h)
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · simpa only [orderedFaceBad, Matrix.cons_val_zero', Matrix.cons_val_succ'] using
      hbad (f 2) (f 1) (f 0) h12.symm h02.symm h01.symm
  · simpa only [orderedFaceBad, Matrix.cons_val_zero', Matrix.cons_val_succ'] using
      hbad (f 1) (f 2) (f 0) h12 h01.symm h02.symm
  · simpa only [orderedFaceBad, Matrix.cons_val_zero', Matrix.cons_val_succ'] using
      hbad (f 2) (f 0) (f 1) h02.symm h12.symm h01
  · exact (hab rfl).elim
  · simpa only [orderedFaceBad, Matrix.cons_val_zero', Matrix.cons_val_succ'] using
      hbad (f 0) (f 2) (f 1) h02 h01 h12.symm
  · simpa only [orderedFaceBad, Matrix.cons_val_zero', Matrix.cons_val_succ'] using
      hbad (f 1) (f 0) (f 2) h01.symm h12 h02
  · simpa only [orderedFaceBad, Matrix.cons_val_zero', Matrix.cons_val_succ'] using
      hbad (f 0) (f 1) (f 2) h01 h02 h12
  · exact (hab rfl).elim

theorem sampled_pair_sections_avoid [Fintype X]
    (bad : I → I → I → X → X → Prop) (σ : Fin 3 → Face 2 I → X) (x₀ : X)
    (havoid : ∀ (e : Face 3 I) (a b : Fin 3), a ≠ b → ∀ s s',
      ¬ orderedFaceBad bad e a b (σ s (facePositions e a)) (σ s' (facePositions e b))) :
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ s s',
      ¬ bad i j k (pairSection (σ s) x₀ i j) (pairSection (σ s') x₀ i k) := by
  let T := fun s => pairSection (σ s) x₀
  have hsym (s : Fin 3) (i j : I) : T s i j = T s j i :=
    pairSection_symmetric (σ s) x₀ i j
  have hordered (i j k : I) (hij : i < j) (hjk : j < k) (s s' : Fin 3) :
      (¬ bad i j k (T s i j) (T s' i k)) ∧
      (¬ bad i k j (T s i k) (T s' i j)) ∧
      (¬ bad j i k (T s i j) (T s' j k)) ∧
      (¬ bad j k i (T s j k) (T s' i j)) ∧
      (¬ bad k i j (T s i k) (T s' j k)) ∧
      (¬ bad k j i (T s j k) (T s' i k)) := by
    let e := indexTriple i j k hij.ne (hij.trans hjk).ne hjk.ne
    have henum : e.val.orderEmbOfFin e.property = tripleEmbedding i j k hij hjk :=
      orderedTriple_enum i j k hij hjk
    have h0 : e.val.orderEmbOfFin e.property 0 = i := by rw [henum]; rfl
    have h1 : e.val.orderEmbOfFin e.property 1 = j := by rw [henum]; rfl
    have h2 : e.val.orderEmbOfFin e.property 2 = k := by rw [henum]; rfl
    have hp := orderedTriple_faces i j k hij hjk
    have hTij (s : Fin 3) : T s i j = σ s (indexPair i j hij.ne) :=
      pairSection_apply (σ s) x₀ i j hij.ne
    have hTik (s : Fin 3) : T s i k = σ s (indexPair i k (hij.trans hjk).ne) :=
      pairSection_apply (σ s) x₀ i k (hij.trans hjk).ne
    have hTjk (s : Fin 3) : T s j k = σ s (indexPair j k hjk.ne) :=
      pairSection_apply (σ s) x₀ j k hjk.ne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTij, hTik]
      simpa [orderedFaceBad, h0, h1, h2, e, hp] using
        havoid e 2 1 (by decide) s s'
    · rw [hTik, hTij]
      simpa [orderedFaceBad, h0, h1, h2, e, hp] using
        havoid e 1 2 (by decide) s s'
    · rw [hTij, hTjk]
      simpa [orderedFaceBad, h0, h1, h2, e, hp] using
        havoid e 2 0 (by decide) s s'
    · rw [hTjk, hTij]
      simpa [orderedFaceBad, h0, h1, h2, e, hp] using
        havoid e 0 2 (by decide) s s'
    · rw [hTik, hTjk]
      simpa [orderedFaceBad, h0, h1, h2, e, hp] using
        havoid e 1 0 (by decide) s s'
    · rw [hTjk, hTik]
      simpa [orderedFaceBad, h0, h1, h2, e, hp] using
        havoid e 0 1 (by decide) s s'
  intro i j k hij hik hjk s s'
  change ¬ bad i j k (T s i j) (T s' i k)
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
    · exact (hordered i j k hij' hjk' s s').1
    · rcases lt_or_gt_of_ne hik with hik' | hki'
      · exact (hordered i k j hik' hkj' s s').2.1
      · simpa only [hsym s' k i] using (hordered k i j hki' hij' s s').2.2.2.1
  · rcases lt_or_gt_of_ne hik with hik' | hki'
    · simpa only [hsym s j i] using (hordered j i k hji' hik' s s').2.2.1
    · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
      · simpa only [hsym s j i, hsym s' k i] using
          (hordered j k i hjk' hki' s s').2.2.2.2.1
      · simpa only [hsym s j i, hsym s' k i] using
          (hordered k j i hkj' hji' s s').2.2.2.2.2

/-- Positive ordered triple mass gives an inhabited triple of symmetric
transversals which simultaneously avoids all prescribed rare cherries. -/
theorem exists_avoiding_ordered_transversals (t : ℕ) (ht : 3 ≤ t)
    {d : ℝ} (hd : 0 < d) :
    ∃ m : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ (X : Type v) [Fintype X] (μ : X → ℝ), Palette.IsProbabilityWeight μ →
      ∀ (B : Fin m → Fin m → Fin m → X → X → X → Prop)
        (bad : Fin m → Fin m → Fin m → X → X → Prop),
      (∀ i j k, i < j → j < k →
        d ≤ mean μ (fun a => mean μ (fun b => event μ (B i j k a b)))) →
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        mean μ (fun a => event μ (bad i j k a)) ≤ τ) →
      ∃ f : Fin t ↪o Fin m, ∃ T : Fin 3 → Fin m → Fin m → X,
        (∀ s i j, T s i j = T s j i) ∧
        (∀ i j k, i < j → j < k →
          B (f i) (f j) (f k) (T 2 (f i) (f j))
            (T 1 (f i) (f k)) (T 0 (f j) (f k))) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ s s',
          ¬ bad i j k (T s i j) (T s' i k)) := by
  obtain ⟨m, τ, hτ, hsample⟩ := K5Sampling.exists_avoiding_inhabited t ht hd
  refine ⟨m, τ, hτ, ?_⟩
  intro X instFinite μ hμ B bad hden hbad
  have hface (e : Face 3 (Fin m)) :
      d ≤ event (piWeight (fun _ : Fin 3 => μ)) (orderedFaceRelation B e) := by
    let f := e.val.orderEmbOfFin e.property
    change d ≤ event (piWeight (fun _ : Fin 3 => μ))
      (fun x => B (f 0) (f 1) (f 2) (x 2) (x 1) (x 0))
    rw [reverse_triple_event hμ]
    exact hden (f 0) (f 1) (f 2)
      (f.strictMono (by decide : (0 : Fin 3) < 1))
      (f.strictMono (by decide : (1 : Fin 3) < 2))
  obtain ⟨f, σ, hσ, havoid⟩ := hsample X μ hμ (orderedFaceRelation B)
    (orderedFaceBad bad) hface (orderedFaceBad_event_le μ bad hbad)
  obtain ⟨x₀, _⟩ := exists_of_event_pos
    (show 0 < event μ (fun _ => True) by simp [event, mean_const hμ])
  let T := fun s => pairSection (σ s) x₀
  refine ⟨f, T, fun s i j => pairSection_symmetric (σ s) x₀ i j, ?_,
    sampled_pair_sections_avoid bad σ x₀ havoid⟩
  intro i j k hij hjk
  have hfij : f i < f j := f.strictMono hij
  have hfjk : f j < f k := f.strictMono hjk
  let e := @indexTriple (Fin t) (fun a b => Classical.propDecidable (a = b))
    i j k hij.ne (hij.trans hjk).ne hjk.ne
  let e' := @indexTriple (Fin m) (fun a b => Classical.propDecidable (a = b))
    (f i) (f j) (f k) hfij.ne (hfij.trans hfjk).ne hfjk.ne
  have hmap : Face.map f.toEmbedding e = e' := by
    apply Subtype.ext
    simp only [Face.map_val, e, e', indexTriple, Finset.map_insert, Finset.map_singleton]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, RelEmbedding.coe_toEmbedding]
  have he := hσ e
  rw [hmap] at he
  dsimp only [e'] at he
  rw [orderedFaceRelation_indexTriple B (f i) (f j) (f k) hfij hfjk] at he
  rw [orderedTriple_faces (f i) (f j) (f k) hfij hfjk] at he
  change B (f i) (f j) (f k) (pairSection (σ 2) x₀ (f i) (f j))
    (pairSection (σ 1) x₀ (f i) (f k)) (pairSection (σ 0) x₀ (f j) (f k))
  rw [pairSection_apply _ _ _ _ hfij.ne,
    pairSection_apply _ _ _ _ (hfij.trans hfjk).ne,
    pairSection_apply _ _ _ _ hfjk.ne]
  simpa using he

end SingletonTransfer.Cherry.PairSystem
