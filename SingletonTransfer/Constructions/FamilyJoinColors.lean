module

public import SingletonTransfer.Constructions.FamilyJoinPartition

/-! # Exact removal and relabelling of independent colors -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w z

variable {k : ℕ} {ι : Type u} {C : ι → Type v} {V : Type w}
  [DecidableEq V] {F : ∀ i, KGraph k (C i)} {G : KGraph k V}

namespace JoinPartition

def colorWithout {A : Type z} (a : A) (c : V → Option A)
    (h : ∀ x, c x ≠ some a) (x : V) : Option {b : A // b ≠ a} :=
  (c x).attachWith (· ≠ a) (by
    intro b hb hab
    exact h x (hb.trans (congrArg some hab)))

omit [DecidableEq V] in
@[simp] theorem colorWithout_map {A : Type z} (a : A) (c : V → Option A)
    (h : ∀ x, c x ≠ some a) (x : V) :
    Option.map Subtype.val (colorWithout a c h x) = c x :=
  Option.unattach_attachWith

def eraseColor {A : Type z} (P : JoinPartition F G A) (a : A)
    (h : ∀ x, P.color x ≠ some a) : JoinPartition F G {b : A // b ≠ a} where
  color := colorWithout a P.color h
  independent := by
    intro b E hE hcolor
    apply P.independent b.val E hE
    intro v hv
    have hm := colorWithout_map a P.color h v
    rw [hcolor v hv] at hm
    exact hm.symm
  data_free := by
    intro i g
    obtain ⟨v, hv⟩ := P.data_free i g
    refine ⟨v, ?_⟩
    intro hn
    have hm := colorWithout_map a P.color h (g v)
    rw [hn] at hm
    exact hv hm.symm

def relabelColors {A : Type z} {B : Type*} (P : JoinPartition F G A)
    (e : A ≃ B) : JoinPartition F G B where
  color := fun v => (P.color v).map e
  independent := by
    intro b E hE hcolor
    apply P.independent (e.symm b) E hE
    intro v hv
    have hh := congrArg (Option.map e.symm) (hcolor v hv)
    simpa using hh
  data_free := by
    intro i g
    obtain ⟨v, hv⟩ := P.data_free i g
    exact ⟨v, by simpa using hv⟩

theorem impossible_with_empty_colors {A : Type z} [IsEmpty A]
    (P : JoinPartition F G A) {i : ι} (g : Embedding (F i) G) : False := by
  obtain ⟨v, hv⟩ := P.data_free i g
  cases h : P.color (g v) with
  | none => exact hv h
  | some a => exact isEmptyElim a

end JoinPartition

end SingletonTransfer.KGraph
