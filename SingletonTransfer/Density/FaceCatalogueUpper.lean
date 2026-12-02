module

public import SingletonTransfer.Regularity.PinnedFaceCatalogueExtraction
public import SingletonTransfer.Density.GoodCoreParameters
public import SingletonTransfer.Density.HypergraphSupersaturation

/-!
# The upper density bound for the same finite catalogue of prescribed realizations

All palette entries and all their realizations are fixed before the test
system and its density surplus. Actual supersaturation, linear constraint
counts, and exact-core extraction then force a member of that fixed family.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FaceCatalogue

open Finset KGraph TestSystem TestDensity Regularity
open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {r n T H : ℕ} {I : Type u} [Fintype I]
  {B : I → Type v} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

def realizationFamily (C : ∀ i, KGraph (r + 2) (B i))
    (R : ∀ i, Finset (Face (r + 1) (B i))) (d : ℚ)
    (type : Family (n := n) (T := T) C R d → Fin H → Fin n)
    (labels : Family (n := n) (T := T) C R d →
      Finset (Fin H) → FacePalette.Profile (Alphabet (r + 1) n T))
    (p : Family (n := n) (T := T) C R d) : KGraph (r + 2) (B p.1 ⊕ Fin H) :=
  (decode (C p.1) p.2.val).realizationGraph (type p) (labels p)

omit [Fintype I] in
theorem realizationFamily_edges_nonempty (C : ∀ i, KGraph (r + 2) (B i))
    (R : ∀ i, Finset (Face (r + 1) (B i))) (d : ℚ)
    (type : Family (n := n) (T := T) C R d → Fin H → Fin n)
    (labels : Family (n := n) (T := T) C R d →
      Finset (Fin H) → FacePalette.Profile (Alphabet (r + 1) n T))
    (hC : ∀ i, (C i).edges.Nonempty) (p : Family (n := n) (T := T) C R d) :
    (realizationFamily C R d type labels p).edges.Nonempty := by
  obtain ⟨e, he⟩ := hC p.1
  exact ⟨e.disjSum ∅, ((decode (C p.1) p.2.val).mem_realizationGraph _ _ _).mpr
    (Or.inl ⟨e, he, rfl⟩)⟩

theorem exists_catalogue_order_for_density_upper
    (hr : 1 ≤ r) (C : ∀ i, KGraph (r + 2) (B i))
    (R : ∀ i, Finset (Face (r + 1) (B i))) (hC : ∀ i, (C i).edges.Nonempty)
    (hlinear : ∀ i, ∀ Y ∈ R i, ∀ Z ∈ R i, Y ≠ Z → (Y.val ∩ Z.val).card ≤ 1)
    (hcore : ∀ i, ∀ e ∈ (C i).edges, ∀ Y ∈ R i, (e ∩ Y.val).card ≤ 1)
    (d : ℚ) {g : ℝ} (hd : 0 ≤ (d : ℝ)) (hg : 0 < g) (hdg : (d : ℝ) + g ≤ 1)
    (hT : r + 2 ≤ T) :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, M ≤ n →
      (T : ℝ) * (T.choose (r + 2) : ℝ) *
        (1 - (d : ℝ) + ((r + 1).choose 2 : ℝ) / n) < 1 →
      ∀ H : ℕ,
        ∀ type : Family (n := n) (T := T) C R d → Fin H → Fin n,
        ∀ labels : Family (n := n) (T := T) C R d →
          Finset (Fin H) → FacePalette.Profile (Alphabet (r + 1) n T),
          ∀ S : TestSystem (r + 2), (S.biUnion id).card = r + 1 →
            (d : ℝ) + g ≤ density C S →
            density (realizationFamily C R d type labels) S ≤ density C S := by
  choose M hM hrun using fun i => exists_pinned_face_catalogue_extraction.{0, v}
    hr (C i) (R i) d hd hg hdg hT
  refine ⟨(∑ i, M i) + 1, by omega, ?_⟩
  intro n hn hsmall H type labels S hS hbaseline
  have hMi (i : I) : M i ≤ n :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (by omega)
  choose η c hη hc N hN hforce using fun i =>
    hrun i n (hMi i) hsmall H (fun p => type ⟨i, p⟩) (fun p => labels ⟨i, p⟩)
  apply density_le (realizationFamily_edges_nonempty C R d type labels hC)
  intro b hb
  by_contra hnot
  have hsurplus : density C S < b := lt_of_not_ge hnot
  have hthreshold : (d : ℝ) + g / 2 < b := by linarith
  obtain ⟨η₀, hη₀, α, hα, N₀, hN₀, hcopies⟩ :=
    exists_supersaturation C (by omega) hC S hsurplus hb.2.1
  choose ζ a hζ ha L hL hgood using fun i => exists_good_core_count_parameters
    (C i) (R i) (by omega) (hlinear i) (hcore i) hthreshold hb.2.1 hα
  let ε := min η₀ (min (finiteLowerBound η) (finiteLowerBound ζ))
  have hε : 0 < ε := lt_min hη₀ (lt_min (finiteLowerBound_pos η hη) (finiteLowerBound_pos ζ hζ))
  let Nall := max N₀ ((∑ i, N i) + (∑ i, L i) + 1)
  obtain ⟨m, hm, G, hfree, hG⟩ := hb.2.2 ε hε Nall
  have hm₀ : N₀ ≤ m := (Nat.le_max_left _ _).trans hm
  have hmpos : 0 < m := hN₀.trans_le hm₀
  have hε₀ : ε ≤ η₀ := min_le_left _ _
  obtain ⟨i, hicopies⟩ := hcopies m hm₀ G (hG.mono_error hε₀)
  have hNi : N i ≤ m :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (show ∑ i, N i ≤ m from (Nat.le_max_right _ _).trans hm |>.trans' (by omega))
  have hLi : L i ≤ m :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (show ∑ i, L i ≤ m from (Nat.le_max_right _ _).trans hm |>.trans' (by omega))
  have hεη : ε ≤ η i := (min_le_right _ _).trans
    ((min_le_left _ _).trans (finiteLowerBound_le η i))
  have hεζ : ε ≤ ζ i := (min_le_right _ _).trans
    ((min_le_right _ _).trans (finiteLowerBound_le ζ i))
  obtain ⟨f₀, hf₀, hcover⟩ := exists_freeCoordinate_of_card_union S (by omega)
    (by simpa only [show r + 2 - 1 = r + 1 by omega] using hS)
  have hgoodcount := hgood i m hLi G S f₀ hf₀ hcover (hG.mono_error hεζ) hicopies.le
  have hgoodpos : 0 < (goodCoreFunctions (C i) (R i) G ((d : ℝ) + g / 2)).card := by
    exact_mod_cast (mul_pos (ha i) (pow_pos (Nat.cast_pos.mpr hmpos) _)).trans_le hgoodcount
  obtain ⟨f, hf⟩ := card_pos.mp hgoodpos
  obtain ⟨hfcopy, hfneighbors⟩ := (mem_goodCoreFunctions (C i) (R i) G _ f).mp hf
  obtain ⟨p, D, hD, _⟩ := hforce i (Fin m) (by simpa only [Fintype.card_fin] using hNi)
    G S f₀ hf₀ hcover (hG.mono (hbaseline.trans hsurplus.le) hεη) (embeddingOfMem hfcopy)
    (by simpa only [Fintype.card_fin, embeddingOfMem] using hfneighbors)
  have hDpos : 0 < D.card := by
    exact_mod_cast (mul_pos (hc i) (pow_pos (Nat.cast_pos.mpr
      (show 0 < Fintype.card (Fin m) by simpa only [Fintype.card_fin] using hmpos)) H)).trans_le hD
  obtain ⟨e, _⟩ := card_pos.mp hDpos
  exact hfree ⟨i, p⟩ ⟨e⟩

end SingletonTransfer.FaceCatalogue
