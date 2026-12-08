module

public import SingletonTransfer.Structure.NonemptyHypergraphonCoordinates

/-!
# Naturality of the actual nonempty hypergraphon coordinates

Restricting a full sample along a vertex embedding restricts its vertex,
proper-face, and edge-coin blocks.  Reading the nonempty coordinates after
this restriction is pointwise equal to restricting the nonempty coordinate
array itself.  The singleton selector is transported by uniqueness, so no
compatibility of arbitrary choices is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Function
open ExchangeableArray (NonemptyFace)
open scoped unitInterval

variable {k : ℕ} {U V Ω : Type*}

/-- The unique point of a singleton is transported by the actual vertex
embedding. -/
theorem singletonVertex_image [DecidableEq V] (f : U ↪ V)
    (s : Finset U) (hs : s.card = 1) :
    singletonVertex (s.image f) (by
      simpa only [Finset.card_image_of_injective _ f.injective] using hs) =
        f (singletonVertex s hs) := by
  have hi : s.image f = {f (singletonVertex s hs)} := by
    simpa only [Finset.image_singleton] using
      congrArg (fun t : Finset U => t.image f) (singletonVertex_spec s hs)
  exact Finset.singleton_injective
    ((singletonVertex_spec (s.image f) _).symm.trans hi)

/-- An actual edge index is transported along the vertex embedding. -/
def mapSampleEdge (f : U ↪ V) (e : EdgeSet k U) : EdgeSet k V :=
  ⟨e.val.map f, by simpa only [Finset.card_map] using e.property⟩

/-- Restriction of the complete actual sample, retaining the corresponding
edge coins as well as every vertex and proper-face coordinate. -/
def restrictSample (f : U ↪ V) (p : SampleSpace k V Ω) : SampleSpace k U Ω :=
  (restrict f p.1, fun e => p.2 (mapSampleEdge f e))

theorem measurable_restrictSample [MeasurableSpace Ω] (f : U ↪ V) :
    Measurable (restrictSample (k := k) (Ω := Ω) f) :=
  ((measurable_restrict f).comp measurable_fst).prodMk
    (.of_eval fun e => (measurable_pi_apply (mapSampleEdge f e)).comp measurable_snd)

/-- All nonempty coordinates commute pointwise with actual vertex
restriction, for every rank including the singleton full-rank case. -/
theorem nonemptyCoordinates_restrictSample [DecidableEq V] (f : U ↪ V)
    (p : SampleSpace k V I) :
    nonemptyCoordinates (restrictSample f p) =
      ExchangeableArray.nonemptyRelabel f (nonemptyCoordinates p) := by
  funext e
  change nonemptyCoordinates (restrictSample f p) e =
    nonemptyCoordinates p (ExchangeableArray.mapNonemptyFace f e)
  have hc : (ExchangeableArray.mapNonemptyFace f e).val.card = e.val.card :=
    Finset.card_image_of_injective _ f.injective
  by_cases ht : e.val.card = k
  · rw [nonemptyCoordinates_of_full _ _ ht,
      nonemptyCoordinates_of_full _ _ (hc.trans ht)]
    change p.2 ⟨e.val.map f, _⟩ = p.2 ⟨e.val.image f, _⟩
    apply congrArg p.2
    apply Subtype.ext
    exact Finset.map_eq_image _ _
  · have ht' : (ExchangeableArray.mapNonemptyFace f e).val.card ≠ k := by
      simpa only [hc] using ht
    by_cases hs : e.val.card = 1
    · rw [nonemptyCoordinates_of_singleton _ _ ht hs,
        nonemptyCoordinates_of_singleton _ _ ht' (hc.trans hs)]
      change p.1.1 (f (singletonVertex e.val hs)) =
        p.1.1 (singletonVertex (e.val.image f) _)
      exact congrArg p.1.1 (singletonVertex_image f e.val hs).symm
    · have hlo : 2 ≤ e.val.card := by have he := e.property.1; omega
      have hhi : e.val.card < k := by have he := e.property.2; omega
      have hlo' : 2 ≤ (ExchangeableArray.mapNonemptyFace f e).val.card := by
        simpa only [hc] using hlo
      have hhi' : (ExchangeableArray.mapNonemptyFace f e).val.card < k := by
        simpa only [hc] using hhi
      rw [nonemptyCoordinates_of_aux _ _ hlo hhi,
        nonemptyCoordinates_of_aux _ _ hlo' hhi']
      change p.1.2 ⟨e.val.map f, _⟩ = p.1.2 ⟨e.val.image f, _⟩
      apply congrArg p.1.2
      apply Subtype.ext
      exact Finset.map_eq_image _ _

end SingletonTransfer.Structure.Hypergraphon
