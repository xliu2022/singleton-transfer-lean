module

public import SingletonTransfer.Palette.RootPatternCatalogue

/-!
# The actual colors occurring in palette tuples

Removing isolated colors leaves a full-support palette. When there is an
allowed tuple, the original palette maps back to this support by sending
its isolated colors to one supported color.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

universe u v
variable {k : ℕ} {V : Type u} {W : Type v}

attribute [local instance] Classical.propDecidable

def tupleSupport (P : Palette k V) : Finset V :=
  P.tuples.biUnion fun t => Finset.univ.image t

@[simp] theorem mem_tupleSupport (P : Palette k V) (v : V) :
    v ∈ P.tupleSupport ↔ ∃ t ∈ P.tuples, ∃ i, t i = v := by
  simp only [tupleSupport, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_univ, true_and]

theorem tuple_mem_support (P : Palette k V) {t : Fin k → V} (ht : t ∈ P.tuples)
    (i : Fin k) : t i ∈ P.tupleSupport :=
  (P.mem_tupleSupport (t i)).mpr ⟨t, ht, i, rfl⟩

theorem tupleSupport_nonempty (P : Palette k V) (hk : 0 < k)
    (hP : P.tuples.Nonempty) : P.tupleSupport.Nonempty := by
  obtain ⟨t, ht⟩ := hP
  exact ⟨t ⟨0, hk⟩, P.tuple_mem_support ht _⟩

/-- Every color in the support has an actual tuple in any larger relation. -/
theorem fullTupleSupport_induce_support {P Q : Palette k V} (hPQ : P.tuples ⊆ Q.tuples) :
    (Q.induce P.tupleSupport).FullTupleSupport := by
  intro v
  obtain ⟨t, ht, i, hi⟩ := (P.mem_tupleSupport v.val).mp v.property
  let s : Fin k → P.tupleSupport := fun j => ⟨t j, P.tuple_mem_support ht j⟩
  refine ⟨s, mem_induce.mpr (hPQ ht), i, ?_⟩
  exact Subtype.ext hi

theorem induce_support_tuples_nonempty {P Q : Palette k V}
    (hPQ : P.tuples ⊆ Q.tuples) (hP : P.tuples.Nonempty) :
    (Q.induce P.tupleSupport).tuples.Nonempty := by
  obtain ⟨t, ht⟩ := hP
  exact ⟨fun i => ⟨t i, P.tuple_mem_support ht i⟩, mem_induce.mpr (hPQ ht)⟩

/-- Isolated colors may be sent to one existing supported color, while
every color used by a tuple is fixed literally. -/
def toTupleSupport (P : Palette k V) (hP : P.tupleSupport.Nonempty) :
    Hom P (P.induce P.tupleSupport) where
  toFun := fun v => if hv : v ∈ P.tupleSupport then ⟨v, hv⟩ else ⟨hP.choose, hP.choose_spec⟩
  map_tuple := by
    intro t ht
    apply mem_induce.mpr
    have he : Subtype.val ∘ (fun v => if hv : v ∈ P.tupleSupport then
        (⟨v, hv⟩ : P.tupleSupport) else ⟨hP.choose, hP.choose_spec⟩) ∘ t = t := by
      funext i
      simp only [Function.comp_apply, P.tuple_mem_support ht i, dite_true]
    simpa only [he] using ht

@[simp] theorem toTupleSupport_apply_of_mem (P : Palette k V)
    (hP : P.tupleSupport.Nonempty) {v : V} (hv : v ∈ P.tupleSupport) :
    (P.toTupleSupport hP v).val = v := by
  simp only [toTupleSupport, hv, dite_true]

theorem tupleSupport_image [DecidableEq W] (P : Palette k V) (f : V → W) :
    (P.image f).tupleSupport = P.tupleSupport.image f := by
  ext w
  simp only [mem_tupleSupport, mem_image, Finset.mem_image]
  constructor
  · rintro ⟨t, ⟨s, hs, rfl⟩, i, hi⟩
    exact ⟨s i, ⟨s, hs, i, rfl⟩, hi⟩
  · rintro ⟨v, ⟨t, ht, i, hi⟩, hv⟩
    refine ⟨f ∘ t, ⟨t, ht, rfl⟩, i, ?_⟩
    simpa only [Function.comp_apply, hi] using hv

theorem card_tupleSupport_le [Fintype V] (P : Palette k V) :
    P.tupleSupport.card ≤ Fintype.card V := Finset.card_le_univ _

theorem card_tupleSupport_image_le [Fintype V] [DecidableEq W]
    (P : Palette k V) (f : V → W) :
    (P.image f).tupleSupport.card ≤ Fintype.card V := by
  rw [tupleSupport_image]
  exact Finset.card_image_le.trans P.card_tupleSupport_le

end SingletonTransfer.Palette
