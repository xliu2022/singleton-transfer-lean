module

public import SingletonTransfer.Structure.EditPairDegree

/-!
# Pair links and ordered completions

Removing a fixed pair gives a uniform link.  Its ordered edge count is
exactly the factorial multiple of the original pair codegree.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

universe u
variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

def pairLink (G : KGraph (m + 2) V) (x y : V) : KGraph m V where
  edges := Finset.univ.filter (fun s : Finset V =>
    s.card = m ∧ x ∉ s ∧ y ∉ s ∧ insert x (insert y s) ∈ G.edges)
  uniform := fun _ hs => (Finset.mem_filter.mp hs).2.1

theorem mem_pairLink (G : KGraph (m + 2) V) (x y : V) (s : Finset V) :
    s ∈ (pairLink G x y).edges ↔
      s.card = m ∧ x ∉ s ∧ y ∉ s ∧ insert x (insert y s) ∈ G.edges := by
  simp [pairLink]

theorem card_pairLink (G : KGraph (m + 2) V) (x y : V) (hxy : x ≠ y) :
    (pairLink G x y).edges.card = pairCodegree G x y := by
  apply Finset.card_bij (fun s _ => insert x (insert y s))
  · intro s hs
    obtain ⟨_, _, _, hs⟩ := (mem_pairLink G x y s).mp hs
    exact (mem_pairEdges G x y _).mpr ⟨hs, by simp, by simp, hxy⟩
  · intro s hs t ht he
    obtain ⟨_, hxs, hys, _⟩ := (mem_pairLink G x y s).mp hs
    obtain ⟨_, hxt, hyt, _⟩ := (mem_pairLink G x y t).mp ht
    ext z
    have hz := Finset.ext_iff.mp he z
    simp only [Finset.mem_insert] at hz
    by_cases hzx : z = x
    · subst z
      simp [hxs, hxt]
    by_cases hzy : z = y
    · subst z
      simp [hys, hyt]
    simpa only [hzx, hzy, false_or] using hz
  · intro e he
    obtain ⟨heG, hxe, hye, _⟩ := (mem_pairEdges G x y e).mp he
    let s := (e.erase x).erase y
    have hxe' : x ∉ s := by simp [s]
    have hye' : y ∉ s := by simp [s]
    have hye1 : y ∈ e.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hye⟩
    have heq : insert x (insert y s) = e := by
      ext z
      by_cases hzx : z = x
      · subst z
        simp [hxe]
      by_cases hzy : z = y
      · subst z
        simp [hye]
      simp [s, hzx, hzy]
    refine ⟨s, (mem_pairLink G x y s).mpr ⟨?_, hxe', hye', by rwa [heq]⟩, heq⟩
    have hc := G.uniform e heG
    dsimp only [s]
    rw [Finset.card_erase_of_mem hye1, Finset.card_erase_of_mem hxe, hc]
    omega

theorem card_pairLink_toPalette (G : KGraph (m + 2) V) (x y : V) (hxy : x ≠ y) :
    (pairLink G x y).toPalette.tuples.card = m.factorial * pairCodegree G x y := by
  rw [card_toPalette, card_pairLink G x y hxy]

end SingletonTransfer.KGraph
