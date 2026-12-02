module

public import SingletonTransfer.Palette.CoreAxisSections

/-! # A true core copy with small root sections lifts to one consistent data pattern -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {s T : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette s (B i) (A i) (C i)}
  {F : ∀ a, KGraph (s + 1) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.not_all_core_root_sums_small (hχ : Admissible P F χ)
    (j : I) (a : κ) [Fintype (V a)] [DecidableEq (V a)]
    (f : KGraph.Embedding (F a) (P j).core)
    {ν : ∀ i, (Fin T → A i) → ℝ}
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (hsupp : ∀ i t, ν i t ≠ 0 → t ∈ (P i).aux.cliqueTuples T)
    (hmarg : ∀ i d x, (∑ t, if t d = x then ν i t else 0) = uniformWeight (A i) x)
    (hT : Fintype.card (V a) ≤ T) {δ : ℝ} (hδ : (Fintype.card (V a) : ℝ) * δ < 1)
    (hsmall : ∀ v, (∑ l, rootMass χ j l (Sum.inl (f v))) ≤ δ) : False := by
  classical
  let e : V a ↪ Fin T := Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin] using hT))
  let ω := piWeight (fun i : {i : I // i ≠ j} => ν i.val)
  let bad (v : V a) (z : ∀ i : {i : I // i ≠ j}, A i.val) : ℝ :=
    if χ (sectionPoint j (Sum.inl (f v)) z) ≠ none then 1 else 0
  let count (ξ : ∀ i : {i : I // i ≠ j}, Fin T → A i.val) : ℝ :=
    ∑ v, bad v (alignedPoint ξ (e v))
  have hbad (v : V a) :
      mean (piWeight (fun i : {i : I // i ≠ j} => uniformWeight (A i.val))) (bad v) ≤ δ := by
    have he : mean (piWeight (fun i : {i : I // i ≠ j} => uniformWeight (A i.val))) (bad v) =
        ∑ l, rootMass χ j l (Sum.inl (f v)) := by
      rw [sum_rootMass_eq_bad]
      have hfun : bad v = indicator (univ.filter fun z =>
          χ (sectionPoint j (Sum.inl (f v)) z) ≠ none) := by
        funext z
        simp only [bad, indicator, mem_filter, mem_univ, true_and]
      rw [hfun, mean_indicator]
    rw [he]
    exact hsmall v
  have havg : mean ω count < 1 := by
    have he : mean ω count = ∑ v, mean ω (fun ξ => bad v (alignedPoint ξ (e v))) := mean_sum _ _
    rw [he]
    have hpoint (v : V a) : mean ω (fun ξ => bad v (alignedPoint ξ (e v))) ≤ δ := by
      rw [mean_alignedPoint (fun i => hmarg i.val)]
      exact hbad v
    exact (sum_le_sum (fun v _ => hpoint v)).trans_lt (by
      simpa only [sum_const, card_univ, nsmul_eq_mul] using hδ)
  obtain ⟨ξ, hξ, hc⟩ := exists_pos_weight_of_mean_lt (isProbabilityWeight_pi (fun i => hν i.val)) havg
  have hnone (v : V a) : χ (sectionPoint j (Sum.inl (f v)) (alignedPoint ξ (e v))) = none := by
    by_contra hn
    have hs : bad v (alignedPoint ξ (e v)) ≤ count ξ := by
      change bad v (alignedPoint ξ (e v)) ≤ ∑ u, bad u (alignedPoint ξ (e u))
      exact single_le_sum (fun u _ => show 0 ≤ bad u (alignedPoint ξ (e u)) by
        dsimp only [bad]; split_ifs <;> norm_num) (mem_univ v)
    rw [show bad v (alignedPoint ξ (e v)) = 1 from ite_eq_left hn] at hs
    exact (not_lt_of_ge hs) hc
  have hrow (i : {i : I // i ≠ j}) : Function.Injective (ξ i) ∧
      (P i.val).aux.IsClique (KGraph.tupleEdge (ξ i)) :=
    ((P i.val).aux.mem_cliqueTuples _).mp (hsupp i.val (ξ i)
      ((prod_ne_zero_iff.mp (ne_of_gt hξ)) i (mem_univ i)))
  let t (v : V a) := sectionPoint j (Sum.inl (f v)) (alignedPoint ξ (e v))
  have ht : Function.Injective t := by
    intro v w hvw
    apply f.injective
    have he := congrArg (fun x : TypeSpace B A => x.val j) hvw
    simpa only [t, sectionPoint_self, Sum.inl.injEq] using he
  have hcoord (i : I) : ∃ p : FacePalette.Profile (C i),
      ∀ E ∈ (F a).edges, E.image (fun v => (t v).val i) ∈ ((P i).profileGraph p).edges := by
    by_cases hij : i = j
    · subst i
      let p : FacePalette.Profile (C j) := fun J => Classical.choice inferInstance
      refine ⟨p, ?_⟩
      intro E hE
      have he : (fun v => (t v).val j) = Sum.inl ∘ f := by funext v; exact sectionPoint_self _ _ _
      rw [he, ← image_image]
      exact ((P j).coreEmbedding p).map_edge _ (f.map_edge E hE)
    · let i' : {i : I // i ≠ j} := ⟨i, hij⟩
      obtain ⟨p, hp⟩ := (P i).aux.exists_completeTuple_of_clique (ξ i') (hrow i').1 (hrow i').2
      let g := KGraph.Embedding.intoCompleteTuple (F a) ((P i).aux.graphOfProfile p)
        (ξ i') (hrow i').1 hp e
      refine ⟨p, ?_⟩
      intro E hE
      have he : (fun v => (t v).val i) = Sum.inr ∘ g := by
        funext v
        exact sectionPoint_other _ _ _ i hij
      rw [he, ← image_image]
      exact ((P i).auxEmbedding p).map_edge _ (g.map_edge E hE)
  choose p hp using hcoord
  let g (i : I) : KGraph.Hom (F a) ((P i).profileGraph (p i)) :=
    ⟨fun v => (t v).val i, hp i⟩
  let emb := embeddingOfProjections (F a) P p t ht g (fun _ _ => rfl)
  obtain ⟨v, hv⟩ := hχ.data_free p a emb
  exact hv (hnone v)

end SingletonTransfer.CoreAxis
