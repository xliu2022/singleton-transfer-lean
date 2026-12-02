module

public import SingletonTransfer.Palette.Embeddings

/-! The actual directed join class, with independent root classes and injectively free data. -/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w z
variable {k : ℕ} {ι : Type u} {C : ι → Type v} {V : Type w} {W : Type z}

def Independent (P : Palette k V) (S : Finset V) : Prop :=
  ∀ t ∈ P.tuples, ¬ ∀ j, t j ∈ S

structure JoinPartition (F : ∀ i, Palette k (C i)) (P : Palette k V) (A : Type*) where
  color : V → Option A
  independent : ∀ a t, t ∈ P.tuples → ¬ ∀ j, color (t j) = some a
  data_free : ∀ i (f : Embedding (F i) P), ∃ v, color (f v) ≠ none

namespace JoinPartition

def comap {F : ∀ i, Palette k (C i)} {P : Palette k V} {Q : Palette k W} {A : Type*}
    (h : JoinPartition F P A) (f : Embedding Q P) : JoinPartition F Q A where
  color := h.color ∘ f
  independent := fun a t ht => h.independent a (f ∘ t) (f.map_tuple t ht)
  data_free := fun i g => h.data_free i (f.comp g)

def colorWithout {A : Type*} (a : A) (c : V → Option A)
    (h : ∀ x, c x ≠ some a) (x : V) : Option {b : A // b ≠ a} :=
  (c x).attachWith (· ≠ a) (by
    intro b hb hab
    exact h x (hb.trans (congrArg some hab)))

@[simp] theorem colorWithout_map {A : Type*} (a : A) (c : V → Option A)
    (h : ∀ x, c x ≠ some a) (x : V) :
    Option.map Subtype.val (colorWithout a c h x) = c x := Option.unattach_attachWith

def eraseColor {F : ∀ i, Palette k (C i)} {P : Palette k V} {A : Type*}
    (h : JoinPartition F P A) (a : A) (ha : ∀ x, h.color x ≠ some a) :
    JoinPartition F P {b : A // b ≠ a} where
  color := colorWithout a h.color ha
  independent := by
    intro b t ht hc
    apply h.independent b.val t ht
    intro j
    have he := colorWithout_map a h.color ha (t j)
    rw [hc j] at he
    exact he.symm
  data_free := by
    intro i f
    obtain ⟨v,hv⟩ := h.data_free i f
    refine ⟨v,?_⟩
    intro hn
    have he := colorWithout_map a h.color ha (f v)
    rw [hn] at he
    exact hv he.symm

def relabelColors {F : ∀ i, Palette k (C i)} {P : Palette k V} {A B : Type*}
    (h : JoinPartition F P A) (e : A ≃ B) : JoinPartition F P B where
  color v := (h.color v).map e
  independent := by
    intro b t ht hc
    apply h.independent (e.symm b) t ht
    intro j
    have he := congrArg (Option.map e.symm) (hc j)
    simpa using he
  data_free := by
    intro i f
    obtain ⟨v,hv⟩ := h.data_free i f
    exact ⟨v,by simpa using hv⟩

theorem impossible_with_empty_colors {F : ∀ i, Palette k (C i)} {P : Palette k V}
    {A : Type*} [IsEmpty A] (h : JoinPartition F P A) {i : ι} (f : Embedding (F i) P) : False := by
  obtain ⟨v,hv⟩ := h.data_free i f
  cases he : h.color (f v) with
  | none => exact hv he
  | some a => exact isEmptyElim a

theorem free_of_outside {F : ∀ i, Palette k (C i)} {P : Palette k V} {Q : Palette k W}
    {A : Type*} (h : JoinPartition F P A) (hout : ¬ Nonempty (JoinPartition F Q A)) :
    P.Free Q := by
  rintro ⟨f⟩
  exact hout ⟨h.comap f⟩

end JoinPartition
end SingletonTransfer.Palette
