module

public import SingletonTransfer.Palette.CoreAxisCandidateConstraints
public import SingletonTransfer.Hypergraph.Blowup

/-! # Selecting core clones using the actual finite linear coloring witness -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

variable {W : Type*} [Fintype W] [DecidableEq W] {B₀ : Type*} [DecidableEq B₀]
  {k M : ℕ} {Q : KGraph k W} {G : KGraph k B₀}

def coreCloneMap (f : KGraph.Embedding (Q.blowup M) G) (v : W) : Fin M ↪ B₀ where
  toFun c := f (v, c)
  inj' := by
    intro c d h
    exact congrArg Prod.snd (f.injective h)

def selectedCoreEmbedding (f : KGraph.Embedding (Q.blowup M) G) (c : W → Fin M) :
    KGraph.Embedding Q G where
  toFun v := f (v, c v)
  injective := by
    intro v w h
    exact congrArg Prod.fst (f.injective h)
  map_edge := by
    intro E hE
    have hc : Function.Injective (fun v : W => (v, c v)) := by
      intro v w h
      exact congrArg Prod.fst h
    have hedge : E.image (fun v => (v, c v)) ∈ (Q.blowup M).edges := by
      apply KGraph.mem_blowup.mpr
      constructor
      · rw [card_image_of_injective _ hc]
        exact Q.uniform E hE
      · simpa only [image_image, Function.comp_def, image_id'] using hE
    simpa only [image_image, Function.comp_def] using f.map_edge _ hedge

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {m : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.exists_selected_core_with_few_candidates (hχ : Admissible P F χ)
    {r ε ell : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (hell : 0 < ell) (hcross : 36 * r ^ 2 < ell * (3 / 4))
    (hbudget : (m : ℝ) * ε + 4 * ε ^ 2 / ell + 4 * ε ^ 2 / (3 / 4) < ell ^ m)
    (j : I) (L : Finset R) (D : R → Finset (A j))
    (hD : ∀ l ∈ L, 9 * r / 10 < mass (uniformWeight (A j)) (D l))
    (hhigh : ∀ l ∈ L, ∀ a ∈ D l, 3 / 4 ≤ rootMass χ j l (Sum.inr a))
    (hdisj : ∀ l l', l ≠ l' → Disjoint (D l) (D l'))
    (hs : 2 ≤ m + 1) (hc : 1 ≤ (Fintype.card R).choose 2)
    (Q : KGraph (m + 2) W)
    (core : KGraph.Embedding
      (Q.blowup (LinearChromatic.witnessOrder (m + 1) ((Fintype.card R).choose 2))) (P j).core)
    (hlinks : ∀ v E (hE : E ∈
        (LinearChromatic.effectiveGraph (m + 1) ((Fintype.card R).choose 2) hs hc).edges),
      (1 - r) * Fintype.card (A j) ≤ ((P j).links
        (Face.map (coreCloneMap core v) ⟨E,
          (LinearChromatic.effectiveGraph (m + 1) ((Fintype.card R).choose 2) hs hc).uniform E hE⟩)).card) :
    ∃ f : KGraph.Embedding Q (P j).core,
      ∀ v, (regularCandidates χ j L ell (f v)).card ≤ 1 := by
  classical
  have hselect (v : W) : ∃ c, (regularCandidates χ j L ell (core (v, c))).card ≤ 1 := by
    apply exists_one_label_linearChromatic (m + 1) hs hc
      (fun c => regularCandidates χ j L ell (core (v, c)))
    intro E hE
    let U : Face (m + 1) (B j) := Face.map (coreCloneMap core v) ⟨E,
      (LinearChromatic.effectiveGraph (m + 1) ((Fintype.card R).choose 2) hs hc).uniform E hE⟩
    have hbound := hχ.common_candidate_labels_card_le_one hr hr3 hε hP hm herr
      hell hcross hbudget j L D hD hhigh hdisj U (hlinks v E hE)
    have he : commonLabels (fun c => regularCandidates χ j L ell (core (v, c))) E =
        commonLabels (regularCandidates χ j L ell) U.val := by
      ext l
      simp only [commonLabels, mem_filter, mem_univ, true_and, U, Face.map_val,
        mem_map, forall_exists_index, and_imp]
      constructor
      · intro h b c hc hcb
        subst b
        exact h c hc
      · intro h c hc
        exact h _ c hc rfl
    rw [he]
    exact hbound
  choose c hc using hselect
  exact ⟨selectedCoreEmbedding core c, hc⟩

end SingletonTransfer.CoreAxis
