module

public import SingletonTransfer.Hypergraph.Faces
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Finite Ramsey theorem for faces

Induction on the face size first makes the color of a face depend only on
its least vertex. A finite pigeonhole argument then selects a homogeneous
set of the required size. The final witness is an order embedding, and the
theorem covers empty faces and target sets smaller than the face size.
-/

@[expose] public section

namespace SingletonTransfer.Ramsey

universe u

private def SubsetRamsey (κ : Type u) (d m n : ℕ) : Prop :=
  ∀ (α : Type) [LinearOrder α] (S : Finset α), n ≤ S.card →
    ∀ C : Finset α → κ, ∃ T : Finset α, T ⊆ S ∧ T.card = m ∧
      ∃ c : κ, ∀ e : Finset α, e ⊆ T → e.card = d → C e = c

private def Focused {α : Type} [LinearOrder α] {κ : Type u}
    (d : ℕ) (C : Finset α → κ) (T : Finset α) : Prop :=
  ∀ x ∈ T, ∃ c : κ, ∀ e : Finset α, e ⊆ T → e.card = d →
    (∀ y ∈ e, x < y) → C (insert x e) = c

/-- Repeatedly homogenize the link at the least available vertex. -/
private theorem exists_focusing_bound {κ : Type u} (d : ℕ)
    (hRamsey : ∀ m : ℕ, ∃ n : ℕ, SubsetRamsey κ d m n) (L : ℕ) :
    ∃ n : ℕ, ∀ (α : Type) [LinearOrder α] (S : Finset α), n ≤ S.card →
      ∀ C : Finset α → κ, ∃ T : Finset α,
        T ⊆ S ∧ T.card = L ∧ Focused d C T := by
  classical
  induction L with
  | zero =>
    refine ⟨0, ?_⟩
    intro α _ S _ C
    refine ⟨∅, Finset.empty_subset S, rfl, ?_⟩
    intro x hx
    simp at hx
  | succ L ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨N, hN⟩ := hRamsey n
    refine ⟨N + 1, ?_⟩
    intro α _ S hS C
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let x := S.min' hSne
    have hxS : x ∈ S := S.min'_mem hSne
    have hlarge : N ≤ (S.erase x).card := by
      rw [Finset.card_erase_of_mem hxS]
      omega
    obtain ⟨H, hHS, hHcard, c, hH⟩ := hN α (S.erase x) hlarge (fun e => C (insert x e))
    obtain ⟨T, hTH, hTcard, hT⟩ := hn α H (by omega) C
    have hTS : T ⊆ S := hTH.trans (hHS.trans (Finset.erase_subset x S))
    have hxT : x ∉ T := by
      intro hx
      exact Finset.notMem_erase x S (hHS (hTH hx))
    refine ⟨insert x T, Finset.insert_subset_iff.mpr ⟨hxS, hTS⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hxT, hTcard]
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyT
      · refine ⟨c, ?_⟩
        intro e he hcard hgt
        apply hH e _ hcard
        intro z hz
        rcases Finset.mem_insert.mp (he hz) with rfl | hzT
        · exact (lt_irrefl x (hgt x hz)).elim
        · exact hTH hzT
      · obtain ⟨cy, hcy⟩ := hT y hyT
        refine ⟨cy, ?_⟩
        intro e he hcard hgt
        apply hcy e _ hcard hgt
        intro z hz
        rcases Finset.mem_insert.mp (he hz) with rfl | hzT
        · have hxy : x ≤ y := S.min'_le y (hTS hyT)
          exact (not_lt_of_ge hxy (hgt x hz)).elim
        · exact hzT

/-- A sufficiently long focused set contains the required homogeneous subset. -/
private theorem exists_subset_ramsey (κ : Type u) [Fintype κ] [Nonempty κ]
    (d m : ℕ) : ∃ n : ℕ, SubsetRamsey κ d m n := by
  classical
  induction d generalizing m with
  | zero =>
    refine ⟨m, ?_⟩
    intro α _ S hS C
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
    refine ⟨T, hTS, hTcard, C ∅, ?_⟩
    intro e _ he
    rw [Finset.card_eq_zero.mp he]
  | succ d ih =>
    obtain ⟨n, hn⟩ := exists_focusing_bound d ih (Fintype.card κ * m)
    refine ⟨n, ?_⟩
    intro α _ S hS C
    obtain ⟨T, hTS, hTcard, hT⟩ := hn α S hS C
    let label : α → κ := fun x =>
      if hx : x ∈ T then (hT x hx).choose else Classical.choice ‹Nonempty κ›
    have hlabel (x : α) (hx : x ∈ T) :
        ∀ e : Finset α, e ⊆ T → e.card = d →
          (∀ y ∈ e, x < y) → C (insert x e) = label x := by
      simpa only [label, dite_eq_left hx] using (hT x hx).choose_spec
    obtain ⟨c, _, hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := T) (t := Finset.univ) (f := label) (n := m)
      (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
      (by simp only [Finset.card_univ, hTcard]; exact le_rfl)
    obtain ⟨H, hH, hHcard⟩ := Finset.exists_subset_card_eq hc
    have hHT : H ⊆ T := hH.trans (Finset.filter_subset _ _)
    refine ⟨H, hHT.trans hTS, hHcard, c, ?_⟩
    intro e he hecard
    have hene : e.Nonempty := Finset.card_pos.mp (by omega)
    let x := e.min' hene
    have hxe : x ∈ e := e.min'_mem hene
    have hxH : x ∈ H := he hxe
    have hxT : x ∈ T := hHT hxH
    have hxcolor : label x = c := (Finset.mem_filter.mp (hH hxH)).2
    have hsub : e.erase x ⊆ T := (Finset.erase_subset x e).trans (he.trans hHT)
    have hcard : (e.erase x).card = d := by
      rw [Finset.card_erase_of_mem hxe, hecard]
      omega
    have hgt : ∀ y ∈ e.erase x, x < y := by
      intro y hy
      exact lt_of_le_of_ne (e.min'_le y (Finset.mem_erase.mp hy).2)
        (Ne.symm (Finset.mem_erase.mp hy).1)
    have hcolor := hlabel x hxT (e.erase x) hsub hcard hgt
    rw [Finset.insert_erase hxe] at hcolor
    exact hcolor.trans hxcolor

/-- Every coloring of fixed-size subsets of a sufficiently large finite
ordered set has a homogeneous subset of the prescribed cardinality. -/
theorem exists_mono_finset (d m : ℕ) (κ : Type u) [Fintype κ] [Nonempty κ] :
    ∃ n : ℕ, ∀ C : Face d (Fin n) → κ,
      ∃ S : Finset (Fin n), S.card = m ∧
        ∃ c : κ, ∀ e : Face d (Fin n), e.val ⊆ S → C e = c := by
  classical
  obtain ⟨n, hn⟩ := exists_subset_ramsey κ d m
  refine ⟨n, ?_⟩
  intro C
  let color : Finset (Fin n) → κ := fun e =>
    if he : e.card = d then C ⟨e, he⟩ else Classical.choice ‹Nonempty κ›
  obtain ⟨S, _, hS, c, hc⟩ := hn (Fin n) Finset.univ (by simp) color
  refine ⟨S, hS, c, ?_⟩
  intro e he
  simpa only [color, dite_eq_left e.property] using hc e.val he e.property

/-- The finite face Ramsey theorem with an actual order embedding of all
target vertices, including when there are no target faces. -/
theorem exists_mono_faces (d m : ℕ) (κ : Type u) [Fintype κ] [Nonempty κ] :
    ∃ n : ℕ, ∀ C : Face d (Fin n) → κ,
      ∃ f : Fin m ↪o Fin n, ∃ c : κ,
        ∀ e : Face d (Fin m), C (Face.map f.toEmbedding e) = c := by
  obtain ⟨n, hn⟩ := exists_mono_finset d m κ
  refine ⟨n, ?_⟩
  intro C
  obtain ⟨S, hS, c, hc⟩ := hn C
  refine ⟨S.orderEmbOfFin hS, c, ?_⟩
  intro e
  apply hc
  intro x hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
  exact S.orderEmbOfFin_mem hS y

/-- Natural-number colors, in the pairwise monochromatic form. -/
theorem exists_mono_faces_fin (d m r : ℕ) (hr : 0 < r) :
    ∃ n : ℕ, ∀ C : Face d (Fin n) → Fin r,
      ∃ f : Fin m ↪o Fin n, ∀ e e' : Face d (Fin m),
        C (Face.map f.toEmbedding e) = C (Face.map f.toEmbedding e') := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨n, hn⟩ := exists_mono_faces d m (Fin r)
  refine ⟨n, ?_⟩
  intro C
  obtain ⟨f, c, hc⟩ := hn C
  exact ⟨f, fun e e' => (hc e).trans (hc e').symm⟩

end SingletonTransfer.Ramsey
