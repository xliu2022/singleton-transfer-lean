module

public import SingletonTransfer.Constructions.DirectedJoinPartition
public import SingletonTransfer.Palette.TupleSupport
public import SingletonTransfer.Palette.BlowupEmbeddings
public import Mathlib.Combinatorics.Pigeonhole

/-! A finite blowup restores every isolated source colour after a
join obstruction has been constructed on the actual tuple supports. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open Finset

universe u v w z
variable {k : ℕ} {ι : Type u} {C : ι → Type v} [∀ i, Fintype (C i)]
  {V : Type w} [Fintype V] {D : ι → Type z}

theorem outside_join_blowup_of_homs
    (F : ∀ i, Palette k (C i)) (B : ∀ i, Palette k (D i))
    (back : ∀ i, Hom (F i) (B i)) (P : Palette k V)
    (q M : ℕ) (hM : 0 < M) (hsize : ∀ i, Fintype.card (C i) ≤ M)
    (hout : ¬ Nonempty (JoinPartition B P (Fin q))) :
    ¬ Nonempty (JoinPartition F (P.blowup ((q + 1) * M)) (Fin q)) := by
  classical
  rintro ⟨H⟩
  let L := (q + 1) * M
  have hfiber (v : V) : ∃ a : Option (Fin q),
      M ≤ (univ.filter fun l : Fin L => H.color (v, l) = a).card := by
    obtain ⟨a, _, ha⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := (univ : Finset (Fin L))) (t := (univ : Finset (Option (Fin q))))
      (f := fun l => H.color (v, l)) (n := M)
      (fun _ _ => mem_univ _) (by simp) (by simp [L])
    exact ⟨a, ha⟩
  choose colour hcolour using hfiber
  let bucket (v : V) := univ.filter fun l : Fin L => H.color (v, l) = colour v
  have hbucket (v : V) : Nonempty (Fin M ↪ bucket v) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin, Fintype.card_coe, bucket] using hcolour v)
  let g (v : V) : Fin M ↪ bucket v := Classical.choice (hbucket v)
  let label (v : V) (l : Fin M) : Fin L := (g v l).val
  have hlabel (v : V) (l : Fin M) : H.color (v, label v l) = colour v :=
    (mem_filter.mp (g v l).property).2
  have hinj (v : V) : Function.Injective (label v) :=
    fun _ _ h => (g v).injective (Subtype.ext h)
  apply hout
  refine ⟨⟨colour, ?_, ?_⟩⟩
  · intro a t ht hall
    let s : Fin k → V × Fin L := fun j => (t j, label (t j) ⟨0, hM⟩)
    have hs : s ∈ (P.blowup L).tuples := mem_blowup.mpr ht
    apply H.independent a s hs
    intro j
    exact (hlabel _ _).trans (hall j)
  · intro i f
    by_contra hnone
    have hall (x : D i) : colour (f x) = none := by
      by_contra hx
      exact hnone ⟨x, hx⟩
    let map : Hom (F i) P := f.toHom.comp (back i)
    obtain ⟨index⟩ := Function.Embedding.nonempty_of_card_le
      (by simpa only [Fintype.card_fin] using hsize i :
        Fintype.card (C i) ≤ Fintype.card (Fin M))
    let e : Embedding (F i) (P.blowup L) := {
      toFun x := (map x, label (map x) (index x))
      injective := by
        intro x y hxy
        have hv : map x = map y := congrArg Prod.fst hxy
        apply index.injective
        apply hinj (map y)
        have hl := congrArg Prod.snd hxy
        simpa only [hv] using hl
      map_tuple := fun t ht => mem_blowup.mpr (map.map_tuple t ht) }
    obtain ⟨x, hx⟩ := H.data_free i e
    apply hx
    exact (hlabel (map x) (index x)).trans (hall (back i x))

theorem outside_join_blowup_of_support
    (F : ∀ i, Palette k (C i)) (hk : 0 < k)
    (hF : ∀ i, (F i).tuples.Nonempty) (P : Palette k V)
    (q M : ℕ) (hM : 0 < M) (hsize : ∀ i, Fintype.card (C i) ≤ M)
    (hout : ¬ Nonempty (JoinPartition
      (fun i => (F i).induce (F i).tupleSupport) P (Fin q))) :
    ¬ Nonempty (JoinPartition F (P.blowup ((q + 1) * M)) (Fin q)) :=
  outside_join_blowup_of_homs F _
    (fun i => (F i).toTupleSupport ((F i).tupleSupport_nonempty hk (hF i)))
    P q M hM hsize hout

end SingletonTransfer.Palette
