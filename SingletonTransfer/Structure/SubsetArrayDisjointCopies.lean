module

public import SingletonTransfer.Structure.SubsetArrayGlobalCoordinate

/-!
# Exact laws of two disjoint induced copies of a subset model

Two vertex-disjoint induced arrays share exactly the empty-face uniform
coordinate. Their full nonempty-face coordinate blocks are independent.
This is an equality of the actual infinite-array laws, proved directly
from the genuine product measure and the pointwise naturality of sampling.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory
open scoped unitInterval

universe u v w z
variable {k : ℕ} {U : Type u} {V : Type v} {W : Type w} {C : Type z}

/-- Nonempty faces carried by disjoint vertex embeddings are distinct
actual coordinates. The nonempty condition excludes the shared global face. -/
theorem mapNonemptyFace_ranges_disjoint [DecidableEq W]
    (f : U ↪ W) (g : V ↪ W) (hfg : ∀ u v, f u ≠ g v) :
    Disjoint (Set.range (mapNonemptyFace (k := k) f))
      (Set.range (mapNonemptyFace (k := k) g)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨e, rfl⟩ ⟨d, hd⟩
  have heq : d.val.image g = e.val.image f :=
    congrArg (fun a : NonemptyFace k W => a.val) hd
  obtain ⟨u, hu⟩ := Finset.card_pos.mp e.property.1
  have hm : f u ∈ d.val.image g := by
    rw [heq]
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hm
  exact hfg u v hv.symm

/-- The whole two nonempty-coordinate blocks have exactly the product law. -/
theorem nonemptyUniform_map_disjoint_copies [DecidableEq W]
    (f : U ↪ W) (g : V ↪ W) (hfg : ∀ u v, f u ≠ g v) :
    (nonemptyUniform k W).map
        (fun u => (nonemptyRelabel f u, nonemptyRelabel g u)) =
      (nonemptyUniform k U).prod (nonemptyUniform k V) :=
  infinitePi_map_embedding_blocks (fun _ : NonemptyFace k W => (volume : Measure I))
    (mapNonemptyFace f) (mapNonemptyFace g) (mapNonemptyFace_ranges_disjoint f g hfg)

/-- Read the common global coordinate and both complete nonempty blocks. -/
def emptyAndCopies [DecidableEq W] (f : U ↪ W) (g : V ↪ W) (u : Array k W I) :
    I × ((NonemptyFace k U → I) × (NonemptyFace k V → I)) :=
  (u (emptyFace k W),
    (nonemptyRelabel f (nonemptyCoordinates u), nonemptyRelabel g (nonemptyCoordinates u)))

theorem measurable_emptyAndCopies [DecidableEq W] (f : U ↪ W) (g : V ↪ W) :
    Measurable (emptyAndCopies (k := k) f g) :=
  (measurable_pi_apply _).prodMk
    (((measurable_nonemptyRelabel f).comp measurable_nonemptyCoordinates).prodMk
      ((measurable_nonemptyRelabel g).comp measurable_nonemptyCoordinates))

/-- The common empty coordinate and both nonempty blocks have the genuine
three-factor product law. -/
theorem uniform_emptyAndCopies_map [DecidableEq W]
    (f : U ↪ W) (g : V ↪ W) (hfg : ∀ u v, f u ≠ g v) :
    (Measure.infinitePi (fun _ : Face k W => (volume : Measure I))).map (emptyAndCopies f g) =
      (volume : Measure I).prod ((nonemptyUniform k U).prod (nonemptyUniform k V)) := by
  let R : (NonemptyFace k W → I) →
      (NonemptyFace k U → I) × (NonemptyFace k V → I) :=
    fun u => (nonemptyRelabel f u, nonemptyRelabel g u)
  have hR : Measurable R :=
    (measurable_nonemptyRelabel f).prodMk (measurable_nonemptyRelabel g)
  calc
    _ = ((Measure.infinitePi (fun _ : Face k W => (volume : Measure I))).map emptySplit).map
        (Prod.map id R) := by
      rw [Measure.map_map (measurable_id.prodMap hR) measurable_emptySplit]
      rfl
    _ = ((volume : Measure I).prod (nonemptyUniform k W)).map (Prod.map id R) := by
      rw [uniform_emptySplit_map]
    _ = ((volume : Measure I).map id).prod ((nonemptyUniform k W).map R) :=
      (Measure.map_prod_map _ _ measurable_id hR).symm
    _ = _ := by
      rw [Measure.map_id]
      exact congrArg ((volume : Measure I).prod) (nonemptyUniform_map_disjoint_copies f g hfg)

theorem measurePreserving_uniform_emptyAndCopies [DecidableEq W]
    (f : U ↪ W) (g : V ↪ W) (hfg : ∀ u v, f u ≠ g v) :
    MeasurePreserving (emptyAndCopies (k := k) f g)
      (Measure.infinitePi (fun _ : Face k W => (volume : Measure I)))
      ((volume : Measure I).prod ((nonemptyUniform k U).prod (nonemptyUniform k V))) :=
  ⟨measurable_emptyAndCopies f g, uniform_emptyAndCopies_map f g hfg⟩

namespace SubsetArrayModel

variable [MeasurableSpace C] [DecidableEq U] [DecidableEq V] [DecidableEq W]

/-- Two actual frozen samples with one common global input and separate
nonempty-coordinate inputs. -/
def pairedFrozenSample (M : SubsetArrayModel k C)
    (p : I × ((NonemptyFace k U → I) × (NonemptyFace k V → I))) :
    Array k U C × Array k V C :=
  (M.frozenSample p.1 p.2.1, M.frozenSample p.1 p.2.2)

omit [DecidableEq W] in
theorem measurable_pairedFrozenSample (M : SubsetArrayModel k C) :
    Measurable (M.pairedFrozenSample (U := U) (V := V)) :=
  (M.measurable_frozenSample.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (M.measurable_frozenSample.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- Restricting one generated sample to the two vertex sets is exactly
generating the corresponding two frozen samples from these coordinate blocks. -/
theorem sample_disjoint_copies (M : SubsetArrayModel k C) (f : U ↪ W) (g : V ↪ W)
    (u : Array k W I) :
    M.pairedFrozenSample (emptyAndCopies f g u) =
      (relabel f (M.sample u), relabel g (M.sample u)) := by
  apply Prod.ext
  · change M.frozenSample (u (emptyFace k W))
      (nonemptyRelabel f (nonemptyCoordinates u)) = _
    rw [M.frozenSample_relabel]
    change relabel f (M.sample (addEmpty (emptySplit u).1 (emptySplit u).2)) = _
    rw [addEmpty_emptySplit]
  · change M.frozenSample (u (emptyFace k W))
      (nonemptyRelabel g (nonemptyCoordinates u)) = _
    rw [M.frozenSample_relabel]
    change relabel g (M.sample (addEmpty (emptySplit u).1 (emptySplit u).2)) = _
    rw [addEmpty_emptySplit]

/-- Exact full joint law of two induced copies on disjoint vertex sets.
Only the global uniform input is shared between the two frozen samples. -/
theorem infiniteSampleLaw_map_disjoint_copies (M : SubsetArrayModel k C)
    (f : U ↪ W) (g : V ↪ W) (hfg : ∀ u v, f u ≠ g v) :
    (M.infiniteSampleLaw W).map (fun x => (relabel f x, relabel g x)) =
      ((volume : Measure I).prod ((nonemptyUniform k U).prod (nonemptyUniform k V))).map
        M.pairedFrozenSample := by
  have hcomp : (fun x : Array k W C => (relabel f x, relabel g x)) ∘ M.sample =
      M.pairedFrozenSample ∘ emptyAndCopies f g := by
    funext u
    exact (M.sample_disjoint_copies f g u).symm
  rw [infiniteSampleLaw,
    Measure.map_map ((measurable_relabel f).prodMk (measurable_relabel g)) M.measurable_sample,
    hcomp, ← Measure.map_map M.measurable_pairedFrozenSample (measurable_emptyAndCopies f g),
    uniform_emptyAndCopies_map f g hfg]

end SubsetArrayModel

end SingletonTransfer.Structure.ExchangeableArray
