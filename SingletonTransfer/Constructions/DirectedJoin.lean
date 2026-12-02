module

public import SingletonTransfer.Constructions.DirectedJoinPartition
public import SingletonTransfer.Palette.CompletionSampling
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Sum

/-! Actual directed joins: preserve the ordered data relation and allow every
injective tuple meeting more than one part. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.DirectedJoin

open Palette TestSystem Finset

universe u v w
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

abbrev Vertex (V : Type u) (q t : ℕ) := V ⊕ (Fin q × Fin t)

def color {q t : ℕ} : Vertex V q t → Option (Fin q)
  | .inl _ => none
  | .inr p => some p.1

def relation (P : Palette 3 V) (q t : ℕ) : Palette 3 (Vertex V q t) where
  tuples := (P.image Sum.inl).tuples ∪ univ.filter
    (fun x => Function.Injective x ∧ ¬ ∃ a, ∀ j, color (x j) = a)

theorem mem_of_mixed (P : Palette 3 V) {q t : ℕ} {x : Fin 3 → Vertex V q t}
    (hx : Function.Injective x) (hc : ¬ ∃ a, ∀ j, color (x j) = a) :
    x ∈ (relation P q t).tuples :=
  mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hx,hc⟩)

@[simp] theorem mem_data (P : Palette 3 V) {q t : ℕ} (x : Fin 3 → V) :
    (Sum.inl ∘ x) ∈ (relation P q t).tuples ↔ x ∈ P.tuples := by
  constructor
  · intro hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨y,hy,he⟩ := Palette.mem_image.mp hx
      have hyx : y = x := funext fun j => Sum.inl.inj (congrFun he j)
      exact hyx ▸ hy
    · exact False.elim ((mem_filter.mp hx).2.2 ⟨none,fun _ => rfl⟩)
  · intro hx
    exact mem_union_left _ (Palette.mem_image.mpr ⟨x,hx,rfl⟩)

theorem rainbow (P : Palette 3 V) (q t : ℕ) (hP : P.Rainbow) :
    (relation P q t).Rainbow := by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact hP.image Sum.inl_injective x hx
  · exact (mem_filter.mp hx).2.1

@[simp] theorem vertex_card (q t : ℕ) :
    Fintype.card (Vertex V q t) = Fintype.card V + q*t := by
  simp [Vertex]

def rootClass {q t : ℕ} (a : Fin q) : Finset (Vertex V q t) :=
  univ.image (fun j : Fin t => Sum.inr (a,j))

omit [Fintype V] in
@[simp] theorem mem_rootClass {q t : ℕ} (a : Fin q) (v : Vertex V q t) :
    v ∈ rootClass a ↔ color v = some a := by
  cases v with
  | inl v => simp [rootClass,color]
  | inr p =>
    rcases p with ⟨i,j⟩
    simp [rootClass,color,Prod.mk.injEq,eq_comm]

omit [Fintype V] in
@[simp] theorem card_rootClass {q t : ℕ} (a : Fin q) :
    (rootClass (V := V) (t := t) a).card = t := by
  rw [rootClass,card_image_of_injective]
  · simp
  · intro i j he
    exact congrArg Prod.snd (Sum.inr.inj he)

def partition {ι : Type v} {C : ι → Type w}
    (F : ∀ i, Palette 3 (C i)) (P : Palette 3 V) (q t : ℕ)
    (hfree : FreeFamily F P) : JoinPartition F (relation P q t) (Fin q) where
  color := color
  independent := by
    intro a x hx hc
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨y,_,rfl⟩ := Palette.mem_image.mp hx
      have hh := hc 0
      simp [color] at hh
    · exact (mem_filter.mp hx).2.2 ⟨some a,hc⟩
  data_free := by
    intro i e
    by_contra hn
    push Not at hn
    have hl : ∀ v : C i, ∃ w : V, e v = Sum.inl w := by
      intro v
      cases hv : e v with
      | inl w => exact ⟨w,rfl⟩
      | inr p => have h := hn v; simp [hv,color] at h
    choose g hg using hl
    apply hfree i
    refine ⟨⟨g,?_,?_⟩⟩
    · intro x y he
      apply e.injective
      rw [hg x,hg y,he]
    · intro x hx
      have he := e.map_tuple x hx
      have heq : e.toFun ∘ x = Sum.inl ∘ (g ∘ x) := funext fun j => hg (x j)
      rw [heq,mem_data] at he
      exact he

end SingletonTransfer.DirectedJoin
