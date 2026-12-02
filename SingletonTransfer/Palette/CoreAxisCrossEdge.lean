module

public import SingletonTransfer.Palette.CoreAxisSections
public import SingletonTransfer.Hypergraph.AnchoredCrossEdge

/-! # Completing actual core-axis sections through support edges -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v w z

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [DecidableEq R]
  {P : ∀ i, CoreFacePalette s (B i) (A i) (C i)}
  {F : ∀ a, KGraph (s + 1) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.no_root_section_edge (hχ : Admissible P F χ) (j : I) (l : R)
    (p₀ : FacePalette.Profile (C j)) (t : Fin (s + 1) → B j ⊕ A j)
    (ht : KGraph.tupleEdge t ∈ ((P j).profileGraph p₀).edges)
    (z : Fin (s + 1) → (∀ i : {i : I // i ≠ j}, A i.val))
    (hz : ∀ a, z a ∈ rootSection χ j l (t a))
    (he : ∀ i : {i : I // i ≠ j}, KGraph.tupleEdge (fun a => z a i) ∈ (P i.val).aux.support.edges) :
    False := by
  classical
  let w (a : Fin (s + 1)) := sectionPoint j (t a) (z a)
  have hcoord (i : I) : ∃ p : FacePalette.Profile (C i),
      KGraph.tupleEdge (fun a => (w a).val i) ∈ ((P i).profileGraph p).edges := by
    by_cases hij : i = j
    · subst i
      exact ⟨p₀, by simpa only [w, sectionPoint_self] using ht⟩
    · obtain ⟨p, hp⟩ := (P i).aux.exists_graphOfProfile_edge (he ⟨i, hij⟩)
      refine ⟨p, ?_⟩
      have hf : (fun a => (w a).val i) = Sum.inr ∘ (fun a => z a ⟨i, hij⟩) := by
        funext a
        exact sectionPoint_other j (t a) (z a) i hij
      rw [hf, KGraph.tupleEdge_comp]
      exact ((P i).auxEmbedding p).map_edge _ hp
  choose p hp using hcoord
  have hit : Function.Injective t :=
    KGraph.injective_of_tupleEdge_card (((P j).profileGraph p₀).uniform _ ht)
  have hiw : Function.Injective w := by
    intro a b hab
    apply hit
    simpa only [w, sectionPoint_self] using congrArg (fun x : TypeSpace B A => x.val j) hab
  have hw : KGraph.tupleEdge w ∈ (profileGraph P p).edges := by
    apply KGraph.mem_clone.mpr
    refine ⟨KGraph.tupleEdge_card w hiw, ?_⟩
    rw [← KGraph.tupleEdge_comp]
    exact (KGraph.mem_tupleEdge_pi _ (Subtype.val ∘ w)).mpr hp
  apply hχ.independent p l _ hw
  intro x hx
  obtain ⟨a, rfl⟩ := KGraph.mem_tupleEdge.mp hx
  exact (mem_rootSection χ j l (t a) (z a)).mp (hz a)

end SingletonTransfer.CoreAxis

namespace SingletonTransfer.CoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {m : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.root_sections_forbid_tuple (hχ : Admissible P F χ)
    {r ε : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (j : I) (l : R) (t : Fin (m + 2) → B j ⊕ A j)
    (hb : 0 < rootMass χ j l (t 0)) (hc : 0 < rootMass χ j l (t 1))
    (hcross : 36 * r ^ 2 < rootMass χ j l (t 0) * rootMass χ j l (t 1))
    (hbudget : (m : ℝ) * ε + 4 * ε ^ 2 / rootMass χ j l (t 0) +
      4 * ε ^ 2 / rootMass χ j l (t 1) < ∏ a : Fin m, rootMass χ j l (t a.succ.succ))
    (p₀ : FacePalette.Profile (C j)) :
    KGraph.tupleEdge t ∉ ((P j).profileGraph p₀).edges := by
  intro ht
  obtain ⟨a, ha, x, y, hx, hy, hxy⟩ := KGraph.exists_anchored_cross_edge
    (fun i : {i : I // i ≠ j} => (P i.val).aux.support)
    hr hr3 hε (fun i => hP i.val) (fun i => hm i.val) (fun d hd i => herr d hd i.val)
    (fun a : Fin m => rootSection χ j l (t a.succ.succ))
    (rootSection χ j l (t 0)) (rootSection χ j l (t 1)) hb hc hcross hbudget
  apply hχ.no_root_section_edge j l p₀ t ht (KGraph.anchoredCompletion a x y)
  · intro d
    cases d using Fin.cases with
    | zero => exact hx
    | succ d =>
      cases d using Fin.cases with
      | zero => exact hy
      | succ d => exact ha d
  · intro i
    simp only [KGraph.anchoredCompletion_coordinate, KGraph.tupleEdge_cons]
    exact hxy i

end SingletonTransfer.CoreAxis
