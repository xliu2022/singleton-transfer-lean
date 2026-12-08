module

public import SingletonTransfer.Structure.HomFreeCleanup
public import Mathlib.Topology.Order.Basic

/-!
# Near-extremal sequences and asymptotically negligible hom-free cleanup

The density is `uniformValue = k! * e(G) / v(G)^k`, as in the manuscript.
The minimum-deletion hom-free core is chosen separately at every finite order.
The finite removal theorem then proves that its normalized deletion cost tends
to zero on every forbidden-free sequence of increasing orders.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Filter
open scoped Topology

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {ι : Type u} {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The paper's notion allows arbitrary orders tending to infinity. -/
def NearExtremal (F : ∀ i, KGraph k (C i)) (n : ℕ → ℕ)
    (G : (j : ℕ) → KGraph k (Fin (n j))) : Prop :=
  Tendsto n atTop atTop ∧ (∀ j, FreeFamily F (G j)) ∧
    Tendsto (fun j => (G j).uniformValue) atTop (nhds (OrdinaryDensity.density F))

omit [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
/-- A closest spanning hom-free subgraph exists at every order, including zero. -/
theorem exists_min_homFree_subgraph (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {n : ℕ} (G : KGraph k (Fin n)) :
    ∃ B : KGraph k (Fin n), B.edges ⊆ G.edges ∧ HomFreeFamily F B ∧
      ∀ D : KGraph k (Fin n), D.edges ⊆ G.edges → HomFreeFamily F D →
        (G.edges \ B.edges).card ≤ (G.edges \ D.edges).card := by
  classical
  let S : Finset (KGraph k (Fin n)) :=
    Finset.univ.filter fun B => B.edges ⊆ G.edges ∧ HomFreeFamily F B
  have hS : S.Nonempty := by
    refine ⟨empty k (Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨Finset.empty_subset _, fun i => empty_homFree (hF i)⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image S
    (fun D => (G.edges \ D.edges).card) hS
  obtain ⟨hsub, hfree⟩ := (Finset.mem_filter.mp hB).2
  refine ⟨B, hsub, hfree, ?_⟩
  intro D hD hDF
  exact hmin D (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD, hDF⟩)

def homFreeCore (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {n : ℕ} (G : KGraph k (Fin n)) :
    KGraph k (Fin n) := Classical.choose (exists_min_homFree_subgraph F hF G)

omit [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem homFreeCore_spec (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {n : ℕ} (G : KGraph k (Fin n)) :
    (homFreeCore F hF G).edges ⊆ G.edges ∧ HomFreeFamily F (homFreeCore F hF G) ∧
      ∀ D : KGraph k (Fin n), D.edges ⊆ G.edges → HomFreeFamily F D →
        (G.edges \ (homFreeCore F hF G).edges).card ≤ (G.edges \ D.edges).card :=
  Classical.choose_spec (exists_min_homFree_subgraph F hF G)

/-- The actual chosen deletion sets have size `o(n^k)` on every free sequence.
This does not require the sequence to be near extremal. -/
theorem tendsto_homFreeCore_deletion [Fintype ι]
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty)
    (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : Tendsto n atTop atTop) (hG : ∀ j, FreeFamily F (G j)) :
    Tendsto (fun j => ((G j).edges \ (homFreeCore F hF (G j)).edges).card /
      ((n j : ℕ) : ℝ) ^ k) atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun j => ha.trans_le (by positivity))
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_homFree_subgraph_of_freeFamily F hk hF (half_pos hε)
    filter_upwards [hn.eventually (eventually_ge_atTop (max N 1))] with j hj
    obtain ⟨B, hsub, hfree, hcost⟩ :=
      hN (n j) ((le_max_left _ _).trans hj) (G j) (hG j)
    have hmin := (homFreeCore_spec F hF (G j)).2.2 B hsub hfree
    have hcount : (((G j).edges \ (homFreeCore F hF (G j)).edges).card : ℝ) ≤
        ε / 2 * (n j : ℝ) ^ k := (Nat.cast_le.mpr hmin).trans hcost
    have hnpos : (0 : ℝ) < n j := Nat.cast_pos.mpr
      ((by decide : 0 < 1).trans_le ((le_max_right _ _).trans hj))
    exact ((div_le_iff₀ (pow_pos hnpos k)).mpr hcount).trans_lt (half_lt_self hε)

/-- Deleting edges has an exact effect on the manuscript's density. -/
theorem uniformValue_sub_eq_deletion {n : ℕ} (G B : KGraph k (Fin n))
    (hsub : B.edges ⊆ G.edges) :
    G.uniformValue - B.uniformValue =
      (k.factorial : ℝ) * ((G.edges \ B.edges).card : ℝ) / (n : ℝ) ^ k := by
  have hc : ((G.edges \ B.edges).card : ℝ) + B.edges.card = G.edges.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  rw [G.uniformValue_eq, B.uniformValue_eq, Fintype.card_fin]
  rw [← hc]
  ring

/-- Hom-free cleanup preserves every limiting edge density. -/
theorem tendsto_uniformValue_homFreeCore [Fintype ι]
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty)
    (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : Tendsto n atTop atTop) (hG : ∀ j, FreeFamily F (G j))
    {a : ℝ} (hp : Tendsto (fun j => (G j).uniformValue) atTop (nhds a)) :
    Tendsto (fun j => (homFreeCore F hF (G j)).uniformValue) atTop (nhds a) := by
  have hd := (tendsto_homFreeCore_deletion F hk hF n G hn hG).const_mul
    (k.factorial : ℝ)
  have he (j : ℕ) : (homFreeCore F hF (G j)).uniformValue =
      (G j).uniformValue - (k.factorial : ℝ) *
        ((((G j).edges \ (homFreeCore F hF (G j)).edges).card : ℝ) / (n j : ℝ) ^ k) := by
    have h := uniformValue_sub_eq_deletion (G j) (homFreeCore F hF (G j))
      (homFreeCore_spec F hF (G j)).1
    rw [mul_div_assoc] at h
    linarith only [h]
  simpa only [he, mul_zero, sub_zero] using hp.sub hd

/-- Lemma 2.2, including preservation of near extremality, for the explicitly
selected spanning subgraphs. -/
theorem NearExtremal.homFreeCore [Fintype ι]
    {F : ∀ i, KGraph k (C i)} (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty)
    {n : ℕ → ℕ} {G : (j : ℕ) → KGraph k (Fin (n j))}
    (hG : NearExtremal F n G) :
    NearExtremal F n (fun j => homFreeCore F hF (G j)) :=
  ⟨hG.1, fun j => ((homFreeCore_spec F hF (G j)).2.1).free,
    tendsto_uniformValue_homFreeCore F hk hF n G hG.1 hG.2.1 hG.2.2⟩

end SingletonTransfer.KGraph
