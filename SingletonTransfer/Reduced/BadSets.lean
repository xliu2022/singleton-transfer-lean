module

public import SingletonTransfer.Reduced.BadSetsInterpolation
public import SingletonTransfer.Ramsey.FiniteSets
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Simultaneous avoidance of small forbidden sets

This is the finite combinatorial content of Lin--Sun--Wang--Zhou,
Lemma 2.8 (arXiv:2605.15105v1).  The classes are arbitrary nonempty
finite types; no reduced hypergraph structure is needed.
-/

@[expose] public section

namespace SingletonTransfer.BadSets

universe u v

/-- Double counting finds a class element incident with fewer than `m`
bad sets when the host has fewer than `q*m` indices. -/
theorem exists_small_bad_degree {I : Type u} [Fintype I]
    {C : Type v} [Fintype C] [Nonempty C] [DecidableEq C] (q m : ℕ)
    (B : I → Finset C) (hI : Fintype.card I < q * m)
    (hB : ∀ i, q * (B i).card ≤ Fintype.card C) :
    ∃ c : C, (Finset.univ.filter fun i => c ∈ B i).card < m := by
  classical
  by_contra h
  push Not at h
  have hcount : (∑ c : C, (Finset.univ.filter fun i => c ∈ B i).card) =
      ∑ i : I, (B i).card := by
    simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow,
      Finset.filter_mem_eq_inter, Finset.univ_inter] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun c i => c ∈ B i) (s := Finset.univ) (t := Finset.univ))
  have hlower : Fintype.card C * m ≤ ∑ i : I, (B i).card := by
    rw [← hcount]
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun c _ => h c))
  have hupper : q * (∑ i : I, (B i).card) ≤ Fintype.card I * Fintype.card C := by
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hB i))
  have hle : q * m * Fintype.card C ≤ Fintype.card I * Fintype.card C := by
    calc
      q * m * Fintype.card C = q * (Fintype.card C * m) := by ac_rfl
      _ ≤ q * (∑ i : I, (B i).card) := Nat.mul_le_mul_left q hlower
      _ ≤ Fintype.card I * Fintype.card C := hupper
  exact (Nat.mul_lt_mul_of_pos_right hI Fintype.card_pos).not_ge hle

private theorem exists_positional_face {V : Type u} [LinearOrder V]
    {d m : ℕ} (M : Face m V) (X : Face d V) (hXM : X.val ⊆ M.val) :
    ∃ L : Face d (Fin m),
      Face.map (M.val.orderEmbOfFin M.property).toEmbedding L = X := by
  classical
  let e := M.val.orderEmbOfFin M.property
  let T : Finset (Fin m) := Finset.univ.filter fun i => e i ∈ X.val
  have hT : T.map e.toEmbedding = X.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      let i := (M.val.orderIsoOfFin M.property).symm ⟨x, hXM hx⟩
      have hi : e i = x := by
        change ((M.val.orderIsoOfFin M.property)
          ((M.val.orderIsoOfFin M.property).symm ⟨x, hXM hx⟩)).val = x
        simp
      refine Finset.mem_map.mpr ⟨i, ?_, hi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ hx⟩
  refine ⟨⟨T, ?_⟩, Subtype.ext hT⟩
  rw [← Finset.card_map e.toEmbedding, hT, X.property]

/-- Simultaneously avoid every forbidden set on a prescribed number of
indices.  Each bad set has size at most `1/(3*k)` of its own class. -/
theorem exists_avoiding_finset (k m : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) :
    ∃ N : ℕ, ∀ (C : Face (k - 1) (Fin N) → Type u)
      [∀ X, Fintype (C X)] [∀ X, Nonempty (C X)]
      (B : ∀ X, Fin N → Finset (C X)),
      (∀ X z, z ∉ X.val → 3 * k * (B X z).card ≤ Fintype.card (C X)) →
      ∃ M : Finset (Fin N), M.card = m ∧
        ∀ X : Face (k - 1) (Fin N), X.val ⊆ M →
          ∃ c : C X, ∀ z ∈ M, z ∉ X.val → c ∉ B X z := by
  classical
  have hface : Nonempty (Face (k - 1) (Fin m)) := by
    have hcard : 0 < Fintype.card (Face (k - 1) (Fin m)) := by
      rw [Face.card, Fintype.card_fin]
      exact Nat.choose_pos (by omega)
    exact Fintype.card_pos_iff.mp hcard
  let : Nonempty (Face (k - 1) (Fin m)) := hface
  obtain ⟨N, hN⟩ := Ramsey.exists_mono_finset m (Fintype.card (BlockHost k m))
    (Face (k - 1) (Fin m))
  refine ⟨N, ?_⟩
  intro C _ _ B hB
  by_contra h
  push Not at h
  have hfail (M : Face m (Fin N)) :
      ∃ L : Face (k - 1) (Fin m),
        ∀ c : C (Face.map (M.val.orderEmbOfFin M.property).toEmbedding L),
          ∃ z ∈ M.val,
            z ∉ (Face.map (M.val.orderEmbOfFin M.property).toEmbedding L).val ∧
              c ∈ B (Face.map (M.val.orderEmbOfFin M.property).toEmbedding L) z := by
    obtain ⟨X, hXM, hX⟩ := h M.val M.property
    obtain ⟨L, hL⟩ := exists_positional_face M X hXM
    refine ⟨L, ?_⟩
    rw [hL]
    exact hX
  let label (M : Face m (Fin N)) : Face (k - 1) (Fin m) := (hfail M).choose
  have hlabel (M : Face m (Fin N)) := (hfail M).choose_spec
  obtain ⟨S, hS, L, hmono⟩ := hN label
  let toFin : BlockHost k m ≃o Fin (Fintype.card (BlockHost k m)) :=
    (Fintype.orderIsoFinOfCardEq (BlockHost k m) rfl).symm
  let f : BlockHost k m ↪o Fin N :=
    toFin.toOrderEmbedding.trans (S.orderEmbOfFin hS)
  let X : Face (k - 1) (Fin N) := Face.map f.toEmbedding (anchors k m)
  let bad (w : BlockHost k m) : Finset (C X) :=
    if w ∈ (anchors k m).val then ∅ else B X (f w)
  have hbad (w : BlockHost k m) : 3 * k * (bad w).card ≤ Fintype.card (C X) := by
    by_cases hw : w ∈ (anchors k m).val
    · simp only [bad, ite_eq_left hw, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
    · simp only [bad, ite_eq_right hw]
      apply hB
      intro hfw
      obtain ⟨w', hw', heq⟩ := Finset.mem_map.mp hfw
      exact hw (f.injective heq ▸ hw')
  have hhost : Fintype.card (BlockHost k m) < (3 * k) * m := by
    simp only [BlockHost, Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]
    have hm : 2 * m + 1 < 3 * m := by omega
    have hmul := Nat.mul_lt_mul_of_pos_left hm (show 0 < k by omega)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm] using hmul
  obtain ⟨c, hc⟩ := exists_small_bad_degree (3 * k) m bad hhost hbad
  let D : Finset (BlockHost k m) := Finset.univ.filter fun w => c ∈ bad w
  obtain ⟨g, hg, havoid⟩ := exists_interpolating k m (by omega) L D hc
  let M : Face m (Fin N) :=
    ⟨Finset.univ.map (g.trans f).toEmbedding, by simp⟩
  have hMS : M.val ⊆ S := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact S.orderEmbOfFin_mem hS (toFin (g i))
  have hcolor : label M = L := hmono M hMS
  have henum : M.val.orderEmbOfFin M.property = g.trans f := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro i
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hXeq : Face.map (M.val.orderEmbOfFin M.property).toEmbedding (label M) = X := by
    rw [hcolor, henum]
    change Face.map (g.toEmbedding.trans f.toEmbedding) L = X
    rw [← Face.map_comp, hg]
  have hcover := hlabel M
  change ∀ c : C (Face.map (M.val.orderEmbOfFin M.property).toEmbedding (label M)),
    ∃ z ∈ M.val,
      z ∉ (Face.map (M.val.orderEmbOfFin M.property).toEmbedding (label M)).val ∧
        c ∈ B (Face.map (M.val.orderEmbOfFin M.property).toEmbedding (label M)) z
    at hcover
  rw [hXeq] at hcover
  obtain ⟨z, hzM, hzX, hcz⟩ := hcover c
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hzM
  have hgi : g i ∉ (anchors k m).val := by
    intro hgi
    exact hzX (Finset.mem_map.mpr ⟨g i, hgi, rfl⟩)
  have hi : i ∉ L.val := by
    intro hi
    apply hgi
    rw [← hg]
    exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  apply havoid i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change c ∈ B X (f (g i)) at hcz
  simpa only [bad, ite_eq_right hgi] using hcz

/-- The simultaneous avoidance lemma with an increasing enumeration of
the surviving indices and a choice in every surviving face class. -/
theorem exists_avoiding_faces (k m : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) :
    ∃ N : ℕ, ∀ (C : Face (k - 1) (Fin N) → Type u)
      [∀ X, Fintype (C X)] [∀ X, Nonempty (C X)]
      (B : ∀ X, Fin N → Finset (C X)),
      (∀ X z, z ∉ X.val → 3 * k * (B X z).card ≤ Fintype.card (C X)) →
      ∃ f : Fin m ↪o Fin N,
        ∃ v : ∀ X : Face (k - 1) (Fin m), C (Face.map f.toEmbedding X),
          ∀ X z, z ∉ X.val → v X ∉ B (Face.map f.toEmbedding X) (f z) := by
  classical
  obtain ⟨N, hN⟩ := exists_avoiding_finset k m hk hkm
  refine ⟨N, ?_⟩
  intro C _ _ B hB
  obtain ⟨M, hM, hchoose⟩ := hN C B hB
  let f : Fin m ↪o Fin N := M.orderEmbOfFin hM
  have hselect (X : Face (k - 1) (Fin m)) :
      ∃ c : C (Face.map f.toEmbedding X),
        ∀ z, z ∉ X.val → c ∉ B (Face.map f.toEmbedding X) (f z) := by
    have hXM : (Face.map f.toEmbedding X).val ⊆ M := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact M.orderEmbOfFin_mem hM i
    obtain ⟨c, hc⟩ := hchoose (Face.map f.toEmbedding X) hXM
    refine ⟨c, ?_⟩
    intro z hz
    apply hc (f z) (M.orderEmbOfFin_mem hM z)
    intro hfz
    obtain ⟨i, hi, hiz⟩ := Finset.mem_map.mp hfz
    exact hz (f.injective hiz ▸ hi)
  exact ⟨f, fun X => (hselect X).choose, fun X => (hselect X).choose_spec⟩

/-- The same conclusion holds on every larger finite index set. -/
theorem exists_avoiding_faces_threshold (k m : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      ∀ (C : Face (k - 1) (Fin N) → Type u)
        [∀ X, Fintype (C X)] [∀ X, Nonempty (C X)]
        (B : ∀ X, Fin N → Finset (C X)),
        (∀ X z, z ∉ X.val → 3 * k * (B X z).card ≤ Fintype.card (C X)) →
        ∃ f : Fin m ↪o Fin N,
          ∃ v : ∀ X : Face (k - 1) (Fin m), C (Face.map f.toEmbedding X),
            ∀ X z, z ∉ X.val → v X ∉ B (Face.map f.toEmbedding X) (f z) := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_avoiding_faces k m hk hkm
  refine ⟨N₀, ?_⟩
  intro N hN C _ _ B hB
  let e : Fin N₀ ↪o Fin N := Fin.castLEOrderEmb hN
  let C' (X : Face (k - 1) (Fin N₀)) := C (Face.map e.toEmbedding X)
  let B' (X : Face (k - 1) (Fin N₀)) (z : Fin N₀) : Finset (C' X) :=
    B (Face.map e.toEmbedding X) (e z)
  have hB' (X : Face (k - 1) (Fin N₀)) (z : Fin N₀) (hz : z ∉ X.val) :
      3 * k * (B' X z).card ≤ Fintype.card (C' X) := by
    apply hB
    intro hez
    obtain ⟨i, hi, hiz⟩ := Finset.mem_map.mp hez
    exact hz (e.injective hiz ▸ hi)
  obtain ⟨f, v, hv⟩ := hN₀ C' B' hB'
  have hselect (X : Face (k - 1) (Fin m)) :
      ∃ c : C (Face.map (f.trans e).toEmbedding X),
        ∀ z, z ∉ X.val → c ∉ B (Face.map (f.trans e).toEmbedding X) ((f.trans e) z) := by
    change ∃ c : C (Face.map (f.toEmbedding.trans e.toEmbedding) X),
      ∀ z, z ∉ X.val → c ∉ B (Face.map (f.toEmbedding.trans e.toEmbedding) X) (e (f z))
    rw [← Face.map_comp]
    exact ⟨v X, hv X⟩
  exact ⟨f.trans e, fun X => (hselect X).choose, fun X => (hselect X).choose_spec⟩

/-- Threshold form retaining the original class indices, convenient for
iterated restrictions of a family of classes. -/
theorem exists_avoiding_finset_threshold (k m : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      ∀ (C : Face (k - 1) (Fin N) → Type u)
        [∀ X, Fintype (C X)] [∀ X, Nonempty (C X)]
        (B : ∀ X, Fin N → Finset (C X)),
        (∀ X z, z ∉ X.val → 3 * k * (B X z).card ≤ Fintype.card (C X)) →
        ∃ M : Finset (Fin N), M.card = m ∧
          ∀ X : Face (k - 1) (Fin N), X.val ⊆ M →
            ∃ c : C X, ∀ z ∈ M, z ∉ X.val → c ∉ B X z := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_avoiding_faces_threshold k m hk hkm
  refine ⟨N₀, ?_⟩
  intro N hN C _ _ B hB
  obtain ⟨f, v, hv⟩ := hN₀ N hN C B hB
  let M : Face m (Fin N) := ⟨Finset.univ.map f.toEmbedding, by simp⟩
  refine ⟨M.val, M.property, ?_⟩
  intro X hXM
  obtain ⟨L, hL⟩ := exists_positional_face M X hXM
  have henum : M.val.orderEmbOfFin M.property = f := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro i
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [henum] at hL
  rw [← hL]
  refine ⟨v L, ?_⟩
  intro z hzM hzX
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hzM
  apply hv L i
  intro hi
  exact hzX (Finset.mem_map.mpr ⟨i, hi, rfl⟩)

/-- Simultaneous avoidance inside any sufficiently large finite subset
of a linearly ordered ambient type, retaining the ambient class labels. -/
theorem exists_avoiding_subset (k m : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) :
    ∃ N₀ : ℕ, ∀ (I : Type v) [LinearOrder I] (Q : Finset I), N₀ ≤ Q.card →
      ∀ (C : Face (k - 1) I → Type u)
        [∀ X, Fintype (C X)] [∀ X, Nonempty (C X)]
        (B : ∀ X, I → Finset (C X)),
        (∀ X z, z ∉ X.val → 3 * k * (B X z).card ≤ Fintype.card (C X)) →
        ∃ M : Finset I, M ⊆ Q ∧ M.card = m ∧
          ∀ X : Face (k - 1) I, X.val ⊆ M →
            ∃ c : C X, ∀ z ∈ M, z ∉ X.val → c ∉ B X z := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_avoiding_faces k m hk hkm
  refine ⟨N₀, ?_⟩
  intro I _ Q hQ C _ _ B hB
  let e : Fin N₀ ↪o I := Q.orderEmbOfCardLe hQ
  let C' (X : Face (k - 1) (Fin N₀)) := C (Face.map e.toEmbedding X)
  let B' (X : Face (k - 1) (Fin N₀)) (z : Fin N₀) : Finset (C' X) :=
    B (Face.map e.toEmbedding X) (e z)
  have hB' (X : Face (k - 1) (Fin N₀)) (z : Fin N₀) (hz : z ∉ X.val) :
      3 * k * (B' X z).card ≤ Fintype.card (C' X) := by
    apply hB
    intro hez
    obtain ⟨i, hi, hiz⟩ := Finset.mem_map.mp hez
    exact hz (e.injective hiz ▸ hi)
  obtain ⟨f, v, hv⟩ := hN₀ C' B' hB'
  let g : Fin m ↪o I := f.trans e
  let M : Face m I := ⟨Finset.univ.map g.toEmbedding, by simp⟩
  refine ⟨M.val, ?_, M.property, ?_⟩
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact Q.orderEmbOfCardLe_mem hQ (f i)
  · intro X hXM
    obtain ⟨L, hL⟩ := exists_positional_face M X hXM
    have henum : M.val.orderEmbOfFin M.property = g := by
      symm
      apply Finset.orderEmbOfFin_unique'
      intro i
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [henum] at hL
    have hLX : Face.map e.toEmbedding (Face.map f.toEmbedding L) = X := by
      exact (Face.map_comp _ _ _).trans hL
    rw [← hLX]
    refine ⟨v L, ?_⟩
    intro z hzM hzX
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hzM
    apply hv L i
    intro hi
    exact hzX (Finset.mem_map.mpr
      ⟨f i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩)

end SingletonTransfer.BadSets
