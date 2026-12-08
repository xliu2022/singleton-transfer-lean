module

public import SingletonTransfer.Structure.TemplateJoin
public import SingletonTransfer.Structure.JoinPalette
public import SingletonTransfer.Structure.JoinSequence

/-! Exact realizations of joined templates, before any asymptotic rounding. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.FiniteWeightedTemplate

open KGraph Palette
open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u v z
variable {k q : ℕ} {D : Type u} {E : Type v} {R : Fin q → Type z}
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

def realizeOn (T : FiniteWeightedTemplate k) (l : D → Fin T.classCount) : KGraph k D :=
  (T.palette.clone l).rainbowPart.toKGraph (rainbowPart_rainbow _)

theorem realizeOn_toPalette (T : FiniteWeightedTemplate k) (l : D → Fin T.classCount) :
    (T.realizeOn l).toPalette = (T.palette.clone l).rainbowPart :=
  toKGraph_toPalette _ (T.symmetric.clone l |>.rainbowPart)

theorem toPalette_injective : Function.Injective (KGraph.toPalette (k := k) (V := D)) := by
  intro G H h
  have hs : G.toPalette.toKGraph G.toPalette_rainbow =
      H.toPalette.toKGraph H.toPalette_rainbow := by
    congr 1
  simpa only [toPalette_toKGraph] using hs

theorem realizeOn_relabel (T : FiniteWeightedTemplate k) (l : D → Fin T.classCount) (e : D ≃ E) :
    (T.realizeOn l).relabel e = T.realizeOn (l ∘ e.symm) := by
  apply toPalette_injective
  apply congrArg Palette.mk
  ext t
  change t ∈ ((T.realizeOn l).relabel e).toPalette.tuples ↔
    t ∈ (T.realizeOn (l ∘ e.symm)).toPalette.tuples
  have he : (tupleEdge (e.symm ∘ t)).image e = tupleEdge t := by
    rw [← tupleEdge_comp]
    congr 1
    funext i
    exact e.apply_symm_apply (t i)
  rw [mem_toPalette, ← he, mem_edges_relabel, ← mem_toPalette,
    realizeOn_toPalette, realizeOn_toPalette]
  simp only [mem_rainbowPart, Palette.mem_clone, Function.comp_assoc]
  apply and_congr_right
  intro _
  constructor
  · intro h i j hij
    exact h (congrArg e.symm hij)
  · exact fun h => e.symm.injective.comp h

def joinLabel (T : FiniteWeightedTemplate k) (l : D → Fin T.classCount) :
    JoinVertex D R → Fin (T.classCount + q) :=
  finSumFinEquiv ∘ Sum.map l id ∘ joinCollapse

omit [DecidableEq D] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem mem_rootExtension_realize_iff (T : FiniteWeightedTemplate k)
    (l : D → Fin T.classCount) (t : Fin k → JoinVertex D R) (ht : Function.Injective t) :
    (Sum.map l id ∘ (joinCollapse ∘ t)) ∈ (T.palette.rootExtension q).tuples ↔
      (joinCollapse ∘ t) ∈ (((T.palette.clone l).rainbowPart).rootExtension q).tuples := by
  rw [mem_rootExtension, mem_rootExtension, hasRoot_map_iff, distinctRoots_map_iff]
  apply or_congr_left
  constructor
  · rintro ⟨f, hf, he⟩
    have hall (i : Fin k) : ∃ d : D, t i = Sum.inl d := by
      have hei := congrFun he i
      cases hi : t i with
      | inl d => exact ⟨d, rfl⟩
      | inr r =>
          simp only [Function.comp_apply, hi, joinCollapse, Sum.map_inr, id_eq] at hei
          cases hei
    choose g hg using hall
    have hginj : Function.Injective g := by
      intro i j hij
      apply ht
      rw [hg i, hg j, hij]
    have hclass : l ∘ g = f := by
      funext i
      have hei := congrFun he i
      simpa only [Function.comp_apply, hg i, joinCollapse, Sum.map_inl, Sum.inl.injEq] using hei.symm
    refine ⟨g, mem_rainbowPart.mpr ⟨Palette.mem_clone.mpr (hclass.symm ▸ hf), hginj⟩, ?_⟩
    funext i
    simp only [Function.comp_apply, hg i, joinCollapse]
  · rintro ⟨g, hg, he⟩
    refine ⟨l ∘ g, Palette.mem_clone.mp (mem_rainbowPart.mp hg).1, ?_⟩
    funext i
    have hei := congrFun he i
    change Sum.inl (l (g i)) = Sum.map l id ((joinCollapse ∘ t) i)
    rw [← hei]
    rfl

theorem realizeOn_joinLabel (T : FiniteWeightedTemplate k) (l : D → Fin T.classCount)
    (q : ℕ) (b w : ℝ) (hb : 0 < b) (hw : 0 < w) (hmass : b + q * w = 1)
    (R : Fin q → Type z) [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] :
    (T.join q b w hb hw hmass).realizeOn (T.joinLabel (R := R) l) =
      canonicalJoin (T.realizeOn l) R := by
  apply toPalette_injective
  refine (realizeOn_toPalette (T.join q b w hb hw hmass) (T.joinLabel (R := R) l)).trans ?_
  have hr := canonicalJoin_toPalette (R := R) (T.realizeOn l)
  rw [T.realizeOn_toPalette l] at hr
  refine Eq.trans ?_ hr.symm
  change (((T.palette.rootExtension q).clone finSumFinEquiv.symm).clone
    (T.joinLabel (R := R) l)).rainbowPart = _
  apply congrArg Palette.mk
  ext t
  change t ∈ (((T.palette.rootExtension q).clone finSumFinEquiv.symm).clone
    (T.joinLabel (R := R) l)).rainbowPart.tuples ↔
      t ∈ ((((T.palette.clone l).rainbowPart).rootExtension q).clone
        (joinCollapse : JoinVertex D R → D ⊕ Fin q)).rainbowPart.tuples
  simp only [mem_rainbowPart, Palette.mem_clone]
  have he : finSumFinEquiv.symm ∘ (T.joinLabel (R := R) l ∘ t) =
      Sum.map l id ∘ (joinCollapse ∘ t) := by
    funext i
    simp only [Function.comp_apply, joinLabel, Equiv.symm_apply_apply]
  change ((finSumFinEquiv.symm ∘ (T.joinLabel (R := R) l ∘ t)) ∈
    (T.palette.rootExtension q).tuples ∧ Function.Injective t) ↔ _
  rw [he]
  constructor
  · rintro ⟨hp, ht⟩
    exact ⟨(T.mem_rootExtension_realize_iff l t ht).mp hp, ht⟩
  · rintro ⟨hp, ht⟩
    exact ⟨(T.mem_rootExtension_realize_iff l t ht).mpr hp, ht⟩

def roundedJoinLabel {n : ℕ} (T : FiniteWeightedTemplate k)
    (q : ℕ) (w b : ℝ) (l : Fin n → Fin T.classCount) :
    Fin (roundedJoinOrder q w b n) → Fin (T.classCount + q) :=
  T.joinLabel l ∘ (roundedJoinEquiv q w b n).symm

/-- A rounded join of a realized data template is exactly a realization of
the joined template under the explicit joined class assignment. -/
theorem roundedJoin_realize (T : FiniteWeightedTemplate k) {n : ℕ}
    (l : Fin n → Fin T.classCount) (q : ℕ) (b w : ℝ)
    (hb : 0 < b) (hw : 0 < w) (hmass : b + q * w = 1) :
    roundedJoin q w b (T.realize l) =
      (T.join q b w hb hw hmass).realize (T.roundedJoinLabel q w b l) := by
  change (canonicalJoin (T.realizeOn l) _).relabel _ =
    (T.join q b w hb hw hmass).realizeOn _
  exact (congrArg (fun G => G.relabel (roundedJoinEquiv q w b n))
    (T.realizeOn_joinLabel l q b w hb hw hmass _).symm).trans
      ((T.join q b w hb hw hmass).realizeOn_relabel (T.joinLabel l) (roundedJoinEquiv q w b n))

end SingletonTransfer.Structure.FiniteWeightedTemplate
