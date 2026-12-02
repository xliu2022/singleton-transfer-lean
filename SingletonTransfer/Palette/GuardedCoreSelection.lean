module

public import SingletonTransfer.Palette.GuardedLabelPairs
public import SingletonTransfer.Palette.GuardedRootThresholds
public import SingletonTransfer.Palette.GuardedDataLift
public import SingletonTransfer.Palette.BlowupEmbeddings
public import SingletonTransfer.Weighted.FewRegularLabels
public import SingletonTransfer.Weighted.ThresholdRootLabel

/-! Selecting actual clones and assigning their final root or data labels. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z y s
variable {I : Type u} [Fintype I] [DecidableEq I]
  {V : I → Type v} {X : I → Type w}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {κ : Type z} {C : κ → Type y} [∀ a, Fintype (C a)] [∀ a, Nonempty (C a)]
  {F : ∀ a, Palette 3 (C a)} {E : ∀ i, Palette 3 (V i)} {q T h : ℕ}
  {W : Type s} [Fintype W]

theorem JoinPartition.exists_core_partition_of_regular_coordinate
    (H : JoinPartition F (pi E) (Fin q)) (g : ∀ i, X i → V i)
    (hg : ∀ i, Function.Injective (g i)) (hR : ∀ i, (E i).Rainbow) {r ε B : ℝ}
    (hr : 0 < r) (hr16 : r ≤ 1/16) (hε : 0 ≤ ε) (hεr : ε ≤ 16*r^2)
    (hP : ∀ i, (E i).GuardCompletionAtLeast (g i) ((1-r)*Fintype.card (X i)))
    (hn : ∀ i, 1 < Fintype.card (X i)) (herr : ∀ i, error (Fin 1) (X i) ≤ ε)
    (herror : 8*ε^2/(8*r) ≤ 8*r) (hqr : (q : ℝ)*r < 1)
    (j : I) (L : Finset (Fin q)) (A : Fin q → Finset (X j))
    (hA : ∀ l ∈ L, 9*r/10 < mass (uniformWeight (X j)) (A l))
    (hhigh : ∀ l ∈ L, ∀ a ∈ A l, 3/4 ≤ H.guardRootMass g j l (g j a))
    (hdisj : ∀ l m, l ≠ m → Disjoint (A l) (A m))
    (hexc : ((Lᶜ).card : ℝ)*r < B)
    {ν : ∀ i, (Fin T → X i) → ℝ}
    (hν : ∀ i, IsProbabilityWeight (ν i))
    (hcomplete : ∀ i t, ν i t ≠ 0 → IsCompleteTuple ((E i).clone (g i)) t)
    (hmarg : ∀ i p x, (∑ t, if t p = x then ν i t else 0) = uniformWeight (X i) x)
    (hF : ∀ a, (F a).Rainbow) (horder : ∀ a, Fintype.card (C a) ≤ h)
    (hT : 2*h ≤ T) (hsmall : (h : ℝ)*(8*B+136*r) < 1/2)
    (Q : Palette 3 W) (core : Embedding (Q.blowup (q.choose 2+1)) (E j)) :
    Nonempty (JoinPartition F Q (Fin q)) := by
  classical
  let instX (i : I) : Nonempty (X i) := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hn i))
  have hselect (v : W) : ∃ c : Fin (q.choose 2+1),
      (H.guardLabels g j L r (core (v,c))).card ≤ 1 := by
    apply exists_clone_with_at_most_one_label_of_card (B := W) (Fintype.card_fin q)
      (fun x => H.guardLabels g j L r (core x)) _ v
    intro x y hxy
    exact H.guardLabels_intersection_card_le_one g hg hR hr hr16 hε hεr hP hn herr
      j L A hA hhigh hdisj (core x) (core y) (fun he => hxy (core.injective he))
  choose c hc using hselect
  let f : Embedding Q (E j) := {
    toFun v := core (v,c v)
    injective := by
      intro v v' hv
      exact congrArg Prod.fst (core.injective hv)
    map_tuple := by
      intro t ht
      exact core.map_tuple (fun l => (t l,c (t l))) (mem_blowup.mpr ht) }
  let p (l : Fin q) (v : W) := H.guardRootMass g j l (f v)
  let χ (v : W) := thresholdRootLabel (fun l => p l v) (8*r)
  have hBpos : 0 < B := (show 0 ≤ ((Lᶜ).card : ℝ)*r by positivity).trans_lt hexc
  have hsum (v : W) (hv : χ v = none) : (∑ l, p l v) ≤ 8*B+136*r := by
    have hp (l : Fin q) : p l v ≤ 8*r := thresholdRootLabel_none hv l
    have hfew : (L.filter (fun l => 128*r^2 < p l v)).card ≤ 1 := hc v
    have hh := sum_le_of_one_large_regular_label (fun l => p l v) L
      (by positivity : 0 ≤ 8*r) (by positivity : 0 ≤ 128*r^2) hp hfew
    rw [Fintype.card_fin] at hh
    have hmul := mul_le_mul_of_nonneg_right hqr.le hr.le
    have hex := mul_lt_mul_of_pos_left hexc (by norm_num : (0 : ℝ) < 8)
    nlinarith only [hh,hmul,hex]
  refine ⟨{ color := χ, independent := ?_, data_free := ?_ }⟩
  · intro l t ht hall
    have hsections (a : Fin 3) : 8*r < H.guardRootMass g j l (f (t a)) :=
      thresholdRootLabel_some (p := fun l' => p l' (t a)) (l := l) (hall a)
    exact ((H.rootFiber_independent l).guarded_three_sections_forbid_tuple g hR hr
      (by linarith only [hr16]) (fun i => (hP i).restricted (hg i)) hn herr herror
      j (f ∘ t) hsections) (f.map_tuple t ht)
  · intro a e
    by_contra! hnone
    apply H.not_all_guarded_root_sums_small g j (hF a) (f.comp e) hν hcomplete hmarg
      (Nat.mul_le_mul_left 2 (horder a) |>.trans hT)
    · have hδ : 0 ≤ 8*B+136*r := by positivity
      have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (horder a) :
        (Fintype.card (C a) : ℝ) ≤ h) hδ
      exact hh.trans_lt hsmall
    · intro v
      exact hsum (e v) (hnone v)

end SingletonTransfer.Palette
