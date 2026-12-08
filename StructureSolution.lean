module

public import SingletonTransfer.Structure.ActualStabilitySpectrum
public import SingletonTransfer.Structure.ExtremalHomeomorphism
public import SingletonTransfer.Structure.FiniteRecoveryAndStability
public import SingletonTransfer.Structure.FiniteLifting
public import SingletonTransfer.Structure.SamplingDisjointGraph

/-! # Proofs of the structural transfer and the complete stability spectrum -/

@[expose] public section

namespace SingletonTransfer
namespace StructureRegistry

open Filter
open scoped Topology BigOperators symmDiff

/-- A finite labelled hypergraph and its order. -/
abbrev Graph (k : ℕ) := Σ n : ℕ, KGraph k (Fin n)

/-- A computable sufficient threshold as a function of rank and largest input order. -/
def threshold (k m : ℕ) : ℕ := SelectorParameters.computedQ k m

noncomputable section
attribute [local instance] Classical.propDecidable

def mapsEdges {k : ℕ} {V W : Type*} [DecidableEq W] (A : KGraph k V)
    (G : KGraph k W) (f : V → W) : Prop := ∀ e ∈ A.edges, e.image f ∈ G.edges

/-- Forbidden copies use injections. The data cleanup also excludes arbitrary homomorphisms. -/
def avoids {k : ℕ} {I V : Type*} [DecidableEq V] (F : I → Graph k) (G : KGraph k V) : Prop :=
  ∀ i, ¬ ∃ f : Fin (F i).1 ↪ V, mapsEdges (F i).2 G f

def homFree {k : ℕ} {I V : Type*} [DecidableEq V] (F : I → Graph k) (G : KGraph k V) : Prop :=
  ∀ i, ¬ ∃ f : Fin (F i).1 → V, mapsEdges (F i).2 G f

/-- Supremal edge density attained in arbitrarily large forbidden-free graphs. -/
def density {k : ℕ} {I : Type*} (F : I → Graph k) : ℝ :=
  sSup {d : ℝ | 0 ≤ d ∧ d ≤ 1 ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : KGraph k (Fin n),
    avoids F G ∧ d ≤ (G.edges.card : ℝ) / n.choose k}

def edgeWeight {k : ℕ} {V : Type*} [Fintype V] (G : KGraph k V) : ℝ :=
  (k.factorial : ℝ) * G.edges.card / (Fintype.card V : ℝ) ^ k

def near {k : ℕ} {I : Type*} (F : I → Graph k) (n : ℕ → ℕ)
    (G : (j : ℕ) → KGraph k (Fin (n j))) : Prop :=
  Tendsto n atTop atTop ∧ (∀ j, avoids F (G j)) ∧
    Tendsto (fun j => edgeWeight (G j)) atTop (𝓝 (density F))

def rename {k : ℕ} {V W : Type*} [DecidableEq W] (G : KGraph k V) (e : V ≃ W) :
    KGraph k W where
  edges := G.edges.image (fun s => s.image e)
  uniform := by
    rintro _ ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.card_image_of_injective s e.injective]
    exact G.uniform s hs

/-- Normalized symmetric difference minimized over every vertex permutation. -/
def edit {k n : ℕ} (G H : KGraph k (Fin n)) : ℝ :=
  (k.factorial : ℝ) / (n : ℝ)^k * @Nat.find
    (fun m => ∃ e : Equiv.Perm (Fin n), (G.edges ∆ (rename H e).edges).card = m)
    (fun _ => Classical.propDecidable _) ⟨_, Equiv.refl _, rfl⟩

def stableWith {k : ℕ} {I : Type*} (F : I → Graph k) (t : ℕ) : Prop :=
  0 < t ∧ ∃ T : (n : ℕ) → Fin t → KGraph k (Fin n),
    ∀ (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j))), near F n G →
      Tendsto (fun j => if ht : 0 < t then
        Finset.univ.inf' (show (Finset.univ : Finset (Fin t)).Nonempty from
          ⟨⟨0, ht⟩, Finset.mem_univ _⟩) (fun i => edit (G j) (T (n j) i)) else 0)
        atTop (𝓝 0)

/-- The least size of a comparison family chosen at every order, or infinity. -/
def stability {k : ℕ} {I : Type*} (F : I → Graph k) : ℕ∞ :=
  if h : ∃ t, stableWith F t then (Nat.find h : ℕ∞) else ⊤

def objective (q k : ℕ) (a s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (q.descFactorial j : ℝ) / (q : ℝ)^j *
    s^j * (1-s)^(k-j)) - (1-a) * (1-s)^k

def transform (q k : ℕ) (a : ℝ) : ℝ := sSup (objective q k a '' Set.Icc 0 1)

abbrev Profile (k : ℕ) := Graph k → Set.Icc (0 : ℝ) 1

def homDensity {k n : ℕ} (A : Graph k) (G : KGraph k (Fin n)) : ℝ :=
  (((Finset.univ.filter (mapsEdges A.2 G)).card : ℕ) : ℝ) / (n : ℝ)^A.1

theorem edgeTest_uniform (k : ℕ) (e : Finset (Fin k))
    (he : e ∈ ({Finset.univ} : Finset (Finset (Fin k)))) : e.card = k :=
  (congrArg Finset.card (Finset.mem_singleton.mp he)).trans
    (Finset.card_univ.trans (Fintype.card_fin k))

def edgeTest (k : ℕ) : Graph k := ⟨k, ⟨{Finset.univ}, edgeTest_uniform k⟩⟩

/-- The product-topology closure of finite homomorphism profiles, restricted to
vanishing forbidden coordinates and maximum edge density. -/
def extremal {k : ℕ} {I : Type*} (F : I → Graph k) : Set (Profile k) :=
  {p | p ∈ closure {v | ∃ n : ℕ, 0 < n ∧ ∃ G : KGraph k (Fin n),
          ∀ A, (v A : ℝ) = homDensity A G} ∧
    (∀ i, (p (F i) : ℝ) = 0) ∧ (p (edgeTest k) : ℝ) = density F}

/-- The induced test on a set of data vertices in standard finite labels. -/
def induced {k : ℕ} (A : Graph k) (S : Finset (Fin A.1)) : Graph k :=
  if S = Finset.univ then A else
    let B : KGraph k S :=
      ⟨Finset.univ.filter (fun e : Finset S => e.card = k ∧ e.image Subtype.val ∈ A.2.edges),
       fun _ he => (Finset.mem_filter.mp he).2.1⟩
    ⟨S.card, rename B (Finset.equivFinOfCardEq rfl)⟩

/-- Each source vertex chooses data or one root independently. A repeated root
on any source edge contributes zero. The remaining data vertices induce a test. -/
def joinCoordinate {k : ℕ} (q : ℕ) (b w : ℝ) (p : Profile k) (A : Graph k) : ℝ :=
  ∑ l : Fin A.1 → Option (Fin q),
    if ∀ t : Fin k → Fin A.1, Finset.univ.image t ∈ A.2.edges →
        ∀ i j a, l (t i) = some a → l (t j) = some a → i = j then
      (∏ v, (l v).elim b (fun _ => w)) *
        (p (induced A (Finset.univ.filter (fun v => l v = none))) : ℝ)
    else 0

def cross {V I : Type*} (l : V → Option I) (e : Finset V) : Prop :=
  (∃ x ∈ e, l x ≠ none) ∧ ∀ x ∈ e, ∀ y ∈ e, l x = l y → l x ≠ none → x = y

def fiber {q n : ℕ} (l : Fin n → Option (Fin q)) (i : Option (Fin q)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => l x = i)

/-- On the original vertices, retain the data edges and add exactly the
crossing rank-k edges that use each root class at most once. -/
def joinEdges {k q n : ℕ} (l : Fin n → Option (Fin q)) (B : KGraph k (fiber l none)) :=
  B.edges.image (fun e => e.image Subtype.val) ∪ (Finset.univ.powersetCard k).filter (cross l)

def recovery {k q : ℕ} {I : Type*} (F : I → Graph k) (H : Graph k) (b w : ℝ) : Prop :=
  ∀ (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j))), near (fun _ : Unit => H) n G →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ l : Fin (n j) → Option (Fin q), ∃ B : KGraph k (fiber l none),
        homFree F B ∧ (∀ e ∈ B.edges, e.image Subtype.val ∈ (G j).edges) ∧
        (∀ i : Fin q, |((fiber l (some i)).card : ℝ) - w * (n j)| ≤ ε * (n j)) ∧
        |((fiber l none).card : ℝ) - b * (n j)| ≤ ε * (n j) ∧
        (∃ J : KGraph k (Fin (n j)), J.edges = joinEdges l B ∧
          homFree (fun _ : Unit => H) J ∧ (((G j).edges ∆ J.edges).card : ℝ) ≤ ε * (n j : ℝ)^k) ∧
        density F - ε ≤ edgeWeight B

abbrev JoinVertices (q m n : ℕ) := Fin n ⊕ (Σ _ : Fin q, Fin m)

def rootLabel {q m n : ℕ} : JoinVertices q m n → Option (Fin q)
  | Sum.inl _ => none
  | Sum.inr x => some x.1

def rootSize (w b : ℝ) (n : ℕ) : ℕ := ⌊(w/b) * n⌋₊

/-- Round every root class down to the same size, then put the join in finite labels. -/
def rounded {k n : ℕ} (q : ℕ) (w b : ℝ) (B : KGraph k (Fin n)) :
    KGraph k (Fin (n + q * rootSize w b n)) := by
  let V := JoinVertices q (rootSize w b n) n
  let edges : Finset (Finset V) := B.edges.image (fun e => e.image Sum.inl) ∪
    (Finset.univ.powersetCard k).filter (cross rootLabel)
  let J : KGraph k V := ⟨edges, by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      rw [Finset.card_image_of_injective _ Sum.inl_injective]
      exact B.uniform _ ha
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2⟩
  exact rename J (Fintype.equivFinOfCardEq (by simp [V, JoinVertices]))

def lifting {k q : ℕ} {I : Type*} (F : I → Graph k) (H : Graph k) (b w : ℝ) : Prop :=
  ∀ (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j))), near F n G →
    ∃ B : (j : ℕ) → KGraph k (Fin (n j)),
      (∀ j, (B j).edges ⊆ (G j).edges ∧ homFree F (B j)) ∧
      Tendsto (fun j => (((G j).edges \ (B j).edges).card : ℝ) / (n j : ℝ)^k) atTop (𝓝 0) ∧
      near F n B ∧ near (fun _ : Unit => H) (fun j => n j + q * rootSize w b (n j))
        (fun j => rounded q w b (B j)) ∧
      ∀ j, |((n j + q * rootSize w b (n j) : ℕ) : ℝ) - (n j : ℝ)/b| ≤ q

def maxOrder {k l : ℕ} (F : Fin (l+1) → Graph k) : ℕ := Finset.univ.sup (fun i => (F i).1)

private theorem avoids_iff {k : ℕ} {I V : Type*} [DecidableEq V]
    (F : I → Graph k) (G : KGraph k V) :
    avoids F G ↔ KGraph.FreeFamily (fun i => (F i).2) G := by
  constructor
  · rintro h i ⟨f⟩
    exact h i ⟨⟨f.toFun, f.injective⟩, f.map_edge⟩
  · rintro h i ⟨f, hf⟩
    exact h i ⟨{toFun := f, injective := f.injective, map_edge := hf}⟩

private theorem homFree_iff {k : ℕ} {I V : Type*} [DecidableEq V]
    (F : I → Graph k) (G : KGraph k V) :
    homFree F G ↔ KGraph.HomFreeFamily (fun i => (F i).2) G := by
  constructor
  · rintro h i ⟨f⟩
    exact h i ⟨f.toFun, f.map_edge⟩
  · rintro h i ⟨f, hf⟩
    exact h i ⟨⟨f, hf⟩⟩

private theorem density_eq {k : ℕ} {I : Type*} (F : I → Graph k) :
    density F = OrdinaryDensity.density (fun i => (F i).2) := by
  simp only [density, OrdinaryDensity.density, OrdinaryDensity.admissible,
    OrdinaryDensity.realizable, avoids_iff, KGraph.edgeDensity, Fintype.card_fin]

private theorem edgeWeight_eq {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : KGraph k V) :
    edgeWeight G = G.uniformValue := (KGraph.uniformValue_eq G).symm

private theorem near_iff {k : ℕ} {I : Type*} (F : I → Graph k) (n : ℕ → ℕ)
    (G : (j : ℕ) → KGraph k (Fin (n j))) :
    near F n G ↔ KGraph.NearExtremal (fun i => (F i).2) n G := by
  simp only [near, KGraph.NearExtremal, avoids_iff, edgeWeight_eq, density_eq]

private theorem edit_eq {k n : ℕ} (G H : KGraph k (Fin n)) :
    edit G H = KGraph.editDistance G H := by
  simp only [edit, KGraph.editDistance, KGraph.editScale, Fintype.card_fin]
  rfl

private theorem stableWith_iff {k : ℕ} {I : Type*} (F : I → Graph k) (t : ℕ) :
    stableWith F t ↔ KGraph.StableWith (fun i => (F i).2) t := by
  simp only [stableWith, KGraph.StableWith, KGraph.comparisonDistance, near_iff, edit_eq]

private theorem stability_eq {k : ℕ} {I : Type*} (F : I → Graph k) :
    stability F = KGraph.stabilityNumber (fun i => (F i).2) := by
  let least (P : ℕ → Prop) : ℕ∞ := if h : ∃ t, P t then (Nat.find h : ℕ∞) else ⊤
  change least (stableWith F) = least (KGraph.StableWith (fun i => (F i).2))
  exact congrArg least (funext fun t => propext (stableWith_iff F t))

private theorem homDensity_eq {k n : ℕ} (A : Graph k) (G : KGraph k (Fin n)) :
    homDensity A G = Structure.finiteHomDensity A G := by
  change homDensity A G = Palette.homDensity A.2.toPalette G.toPalette (WeightedKernel.uniformFinWeight n)
  rw [Palette.homDensity_uniformFin, Fintype.card_fin]
  have hf : Finset.univ.filter (mapsEdges A.2 G) = Palette.homFunctions A.2.toPalette G.toPalette := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (KGraph.mem_homFunctions_toPalette_iff_edges A.2 G f).symm
  unfold homDensity
  rw [hf]

private theorem extremal_eq {k : ℕ} {I : Type*} (F : I → Graph k) :
    extremal F = Structure.extremalProfiles F := by
  have hf : {p : Profile k | ∃ n : ℕ, 0 < n ∧ ∃ G : KGraph k (Fin n),
      ∀ A, (p A : ℝ) = homDensity A G} = Structure.finiteProfiles k := by
    ext p
    constructor
    · rintro ⟨n, hn, G, h⟩
      exact ⟨n, hn, G, funext fun A => Subtype.ext ((homDensity_eq A G).symm.trans (h A).symm)⟩
    · rintro ⟨n, hn, G, rfl⟩
      exact ⟨n, hn, G, fun A => (homDensity_eq A G).symm⟩
  simp only [extremal, hf, density_eq, Structure.extremalProfiles, Structure.limitProfiles]
  rfl

private theorem induced_eq {k : ℕ} (A : Graph k) (S : Finset (Fin A.1)) :
    induced A S = Structure.inducedTest A S := by
  rcases A with ⟨n, G⟩
  unfold induced Structure.inducedTest
  congr!

private theorem coordinate_eq {k : ℕ} (q : ℕ) (b w : ℝ) (p : Profile k) (A : Graph k) :
    joinCoordinate q b w p A = Structure.joinProfileCoordinate q b w p A := by
  apply Finset.sum_congr rfl
  intro l _
  have valid : (∀ t : Fin k → Fin A.1, Finset.univ.image t ∈ A.2.edges →
      ∀ i j a, l (t i) = some a → l (t j) = some a → i = j) ↔
      Palette.NoRepeatedRootLabels A.2.toPalette l := by
    simp only [Palette.NoRepeatedRootLabels, KGraph.mem_toPalette, KGraph.tupleEdge]
  simp only [valid, induced_eq]
  by_cases h : Palette.NoRepeatedRootLabels A.2.toPalette l
  · simp only [ite_eq_left h]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    cases l v <;> simp [Structure.rootLabelWeight]
  · simp only [ite_eq_right h]

private theorem joinEdges_eq {k q n : ℕ} (l : Fin n → Option (Fin q))
    (B : KGraph k (fiber l none)) : (KGraph.partitionJoinOn l B).edges = joinEdges l B := by
  ext e
  simp only [KGraph.partitionJoinOn, KGraph.mem_partitionJoin, KGraph.partitionDataGraph,
    joinEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  constructor
  · exact Or.imp And.left id
  · rintro (h | h)
    · refine Or.inl ⟨h, ?_⟩
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp y.property).2
    · exact Or.inr h

set_option backward.isDefEq.respectTransparency false in
private theorem rounded_eq {k n : ℕ} (q : ℕ) (w b : ℝ) (B : KGraph k (Fin n)) :
    rounded q w b B = KGraph.roundedJoin q w b B := by
  unfold rounded KGraph.roundedJoin KGraph.roundedJoinEquiv
  apply KGraph.ext
  dsimp only [rename, KGraph.relabel, KGraph.canonicalJoin, KGraph.joinCrossEdges,
    rootSize, KGraph.roundedRootSize, KGraph.roundedJoinOrder, KGraph.JoinVertex, JoinVertices]
  congr 1
  ext e
  have hlabel (x : JoinVertices q (rootSize w b n) n) :
      rootLabel x = KGraph.joinRootLabel (D := Fin n) (R := fun _ : Fin q => Fin (rootSize w b n)) x := by
    cases x <;> rfl
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, Finset.mem_image, cross, KGraph.RootAdmissible, hlabel]

private theorem near_single {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : KGraph k V) (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j))) :
    near (fun _ : Unit => Structure.finiteTestOf H) n G ↔
      KGraph.NearExtremal (fun _ : Unit => H) n G :=
  (near_iff _ _ _).trans (KGraph.nearExtremal_relabel_source_iff
    (fun _ : Unit => H) (fun _ => Fintype.equivFin V) n G)

theorem threshold_eq {k l : ℕ} (F : Fin (l+1) → Graph k) :
    threshold k (maxOrder F) = Structure.forbiddenThreshold k (fun i => Fin (F i).1) := by
  simp only [threshold, maxOrder, Structure.forbiddenThreshold, Structure.forbiddenOrder, Fintype.card_fin]

/-- Standard finite labels for the canonical forbidden hypergraph of Proposition 2.3. -/
noncomputable def target {r l : ℕ} (F : Fin (l+1) → Graph (r+3)) (hF : ∀ i, (F i).2.edges.Nonempty)
    (q : ℕ) (hq : threshold (r+3) (maxOrder F) ≤ q) : Graph (r+3) :=
  Structure.finiteTestOf (Structure.forbiddenGraph (fun i => (F i).2) hF (by omega) q
    ((threshold_eq F).symm.le.trans hq))

/-- Theorem 1.1, for the same graph in every clause. -/
theorem structural_transfer {r l : ℕ} (F : Fin (l+1) → Graph (r+3))
    (hF : ∀ i, (F i).2.edges.Nonempty) (q : ℕ) (hq : threshold (r+3) (maxOrder F) ≤ q) :
    let H := target F hF q hq
    let single := fun _ : Unit => H
    H.2.edges.Nonempty ∧ density single = transform q (r+3) (density F) ∧
      ∃ b w : ℝ, 0 < b ∧ 0 < w ∧ b + q*w = 1 ∧
        objective q (r+3) (density F) (1-b) = transform q (r+3) (density F) ∧
        (∃ J : extremal F ≃ₜ extremal single, ∀ p A, ((J p).val A : ℝ) = joinCoordinate q b w p.val A) ∧
        recovery (q := q) F H b w ∧ lifting (q := q) F H b w ∧ stability single = stability F := by
  let f := fun i => (F i).2
  have hq' := (threshold_eq F).symm.le.trans hq
  let H := Structure.forbiddenGraph f hF (by omega) q hq'
  let M := Structure.optimalJoinMasses f hF (by omega) q hq'
  have facts := Structure.proposition_2_3.{0,0,0} f hF (by omega) q hq'
  dsimp only
  refine ⟨?_, ?_, M.dataMass, M.rootMass, M.data_pos, M.root_pos, M.sum_one, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := facts.2.2.2.2.1
    exact ⟨_, (KGraph.mem_edges_relabel H (Fintype.equivFin _) e).mpr he⟩
  · rw [density_eq, density_eq]
    exact (Structure.density_finiteTestOf (fun _ : Unit => H)).trans facts.2.2.2.2.2.1
  · rw [density_eq]
    exact M.maximizes
  · rw [extremal_eq, extremal_eq]
    refine ⟨Structure.extremalProfiles_joinHomeomorph F hF hq' M, ?_⟩
    intro p A
    change Structure.joinProfileCoordinate q M.dataMass M.rootMass p.val A = _
    exact (coordinate_eq q M.dataMass M.rootMass p.val A).symm
  · intro n G hG ε hε
    have h := Structure.eventually_finiteCanonicalApproximation f hF q hq' G
      ((near_single H n G).mp hG) ε hε
    filter_upwards [h] with j hj
    obtain ⟨l, B, hsub, hf, hJ, hr, hd, hedit, hden⟩ := hj
    refine ⟨l, B, (homFree_iff F B).mpr hf, ?_, hr, hd, ?_, ?_⟩
    · intro e he
      exact (KGraph.mem_edges_induce _ _ _).mp (hsub he)
    · let J := KGraph.partitionJoinOn l B
      refine ⟨J, joinEdges_eq l B, (homFree_iff _ _).mpr ?_, hedit⟩
      intro _ hg
      obtain ⟨g⟩ := hg
      exact hJ ⟨g.comp (H.relabelEmbedding (Fintype.equivFin _)).toHom⟩
    · calc
        density F - ε = OrdinaryDensity.density f - ε := congrArg (fun a : ℝ => a - ε) (density_eq F)
        _ ≤ B.uniformValue := hden
        _ = edgeWeight B := (edgeWeight_eq B).symm
  · intro n G hG
    obtain ⟨hsub, hdelete, hnear, hj, hsize⟩ :=
      KGraph.proposition_4_4 f hF (by omega) q hq' ((near_iff F n G).mp hG)
    let B := fun j => KGraph.homFreeCore f hF (G j)
    refine ⟨B, fun j => ⟨(hsub j).1, (homFree_iff F _).mpr (hsub j).2⟩,
      hdelete, (near_iff F n B).mpr hnear, ?_, hsize⟩
    simp only [rounded_eq]
    exact (near_single H _ _).mpr hj
  · rw [stability_eq, stability_eq]
    exact (Structure.stabilityNumber_singleton_finiteTestOf H).trans
      (Structure.stabilityNumber_eq_forbiddenGraph f hF q hq').symm

/-- Corollary 1.2, including the constructed finite seeds and the infinite case. -/
theorem stability_spectrum (t : ℕ∞) (ht : 0 < t) :
    ∃ H : Graph 3, H.2.edges.Nonempty ∧ stability (fun _ : Unit => H) = t := by
  obtain ⟨n, H, he, h⟩ := Structure.corollary_1_2 t ht
  exact ⟨⟨n, H⟩, he, (stability_eq _).trans h⟩

end
end StructureRegistry
end SingletonTransfer
