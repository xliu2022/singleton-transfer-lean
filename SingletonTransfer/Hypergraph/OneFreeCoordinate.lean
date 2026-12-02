module

public import SingletonTransfer.Hypergraph.TestSystem
public import Mathlib.Logic.Equiv.Prod

/-!
# Exact domains with one free coordinate

The free coordinate is arbitrary.  The other coordinates retain their original
names, so no permutation convention is built into the counting identities.
-/

@[expose] public section

namespace SingletonTransfer.TestSystem

universe u v

variable {k : ℕ} {V : Type u} {W : Type v}

/-- Coordinates other than the designated free coordinate. -/
abbrev OtherPositions (f : Fin k) := {i : Fin k // i ≠ f}

theorem card_otherPositions (f : Fin k) : Fintype.card (OtherPositions f) = k - 1 := by
  change Fintype.card {i : Fin k // ¬ i = f} = _
  simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- No test uses the designated coordinate. -/
def Avoids (S : TestSystem k) (f : Fin k) : Prop :=
  ∀ U ∈ S, f ∉ U

/-- Every other coordinate occurs in at least one test. -/
def CoversOthers (S : TestSystem k) (f : Fin k) : Prop :=
  ∀ i : OtherPositions f, ∃ U ∈ S, i.val ∈ U

/-- The manuscript's union-size hypothesis supplies exactly one free coordinate. -/
theorem exists_freeCoordinate_of_card_union (S : TestSystem k) (hk : 0 < k)
    (hS : (S.biUnion id).card = k - 1) :
    ∃ f : Fin k, Avoids S f ∧ CoversOthers S f := by
  have hmissing : ∃ f : Fin k, f ∉ S.biUnion id := by
    by_contra hn
    push Not at hn
    have heq : S.biUnion id = Finset.univ := Finset.eq_univ_iff_forall.mpr hn
    have : k = k - 1 := by simpa [heq] using hS
    omega
  obtain ⟨f, hf⟩ := hmissing
  have heq : S.biUnion id = Finset.univ.erase f := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => hf (h ▸ hi), Finset.mem_univ _⟩
    · simp [hS]
  refine ⟨f, ?_, ?_⟩
  · intro U hU hUf
    exact hf (Finset.mem_biUnion.mpr ⟨U, hU, hUf⟩)
  · intro i
    have hi : i.val ∈ S.biUnion id := by
      rw [heq]
      simp [i.property]
    exact Finset.mem_biUnion.mp hi

/-- Assemble an assignment to the other coordinates and the final value. -/
def completeTuple (f : Fin k) (x : OtherPositions f → V) (v : V) : Fin k → V :=
  fun i => if hi : i = f then v else x ⟨i, hi⟩

@[simp] theorem completeTuple_free (f : Fin k) (x : OtherPositions f → V) (v : V) :
    completeTuple f x v f = v := by simp [completeTuple]

@[simp] theorem completeTuple_other (f : Fin k) (x : OtherPositions f → V) (v : V)
    (i : OtherPositions f) : completeTuple f x v i.val = x i := by
  simp [completeTuple, i.property]

@[simp] theorem completeTuple_restrict (f : Fin k) (x : Fin k → V) :
    completeTuple f (fun i => x i.val) (x f) = x := by
  funext i
  by_cases hi : i = f <;> simp [completeTuple, hi]

theorem completeTuple_injective (f : Fin k) :
    Function.Injective (fun p : V × (OtherPositions f → V) => completeTuple f p.2 p.1) := by
  intro x y h
  apply Prod.ext
  · simpa using congrFun h f
  · funext i
    simpa using congrFun h i.val

theorem completeTuple_comp (f : Fin k) (x : OtherPositions f → V) (v : V)
    (e : V → W) :
    e ∘ completeTuple f x v = completeTuple f (e ∘ x) (e v) := by
  funext i
  by_cases hi : i = f <;> simp [completeTuple, hi]

section Finite

variable [Fintype V] [DecidableEq V]

/-- The exact set of assignments to the tested coordinates. -/
def prefixDomain (S : TestSystem k) (Q : Relations S V) (f : Fin k)
    (hf : Avoids S f) : Finset (OtherPositions f → V) :=
  Finset.univ.filter fun x => ∀ U : S,
    (fun i : U.val => x ⟨i.val, fun h => hf U.val U.property (h ▸ i.property)⟩) ∈ Q U

@[simp] theorem prefixDomain_full (S : TestSystem k) (f : Fin k) (hf : Avoids S f) :
    prefixDomain S (Relations.full S : Relations S V) f hf = Finset.univ := by
  ext x
  simp [prefixDomain, Relations.full]

theorem card_prefixDomain_full (S : TestSystem k) (f : Fin k) (hf : Avoids S f) :
    (prefixDomain S (Relations.full S : Relations S V) f hf).card =
      Fintype.card V ^ (k - 1) := by
  rw [prefixDomain_full, Finset.card_univ, Fintype.card_fun, card_otherPositions]

@[simp] theorem mem_prefixDomain {S : TestSystem k} {Q : Relations S V} {f : Fin k}
    {hf : Avoids S f} {x : OtherPositions f → V} :
    x ∈ prefixDomain S Q f hf ↔ ∀ U : S,
      (fun i : U.val => x ⟨i.val, fun h => hf U.val U.property (h ▸ i.property)⟩) ∈ Q U := by
  simp [prefixDomain]

/-- A cylinder, with an arbitrary permitted set in the free coordinate. -/
def cylinder (f : Fin k) (K : Finset (OtherPositions f → V)) (B : Finset V) :
    Finset (Fin k → V) :=
  (B ×ˢ K).image fun p => completeTuple f p.2 p.1

omit [Fintype V] in
@[simp] theorem mem_cylinder {f : Fin k} {K : Finset (OtherPositions f → V)}
    {B : Finset V} {x : Fin k → V} :
    x ∈ cylinder f K B ↔ x f ∈ B ∧ (fun i : OtherPositions f => x i.val) ∈ K := by
  constructor
  · intro hx
    obtain ⟨⟨v, y⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    simpa using (Finset.mem_product.mp hp)
  · rintro ⟨hv, hy⟩
    exact Finset.mem_image.mpr ⟨(x f, fun i => x i.val),
      Finset.mem_product.mpr ⟨hv, hy⟩, completeTuple_restrict f x⟩

omit [Fintype V] in
theorem card_cylinder (f : Fin k) (K : Finset (OtherPositions f → V)) (B : Finset V) :
    (cylinder f K B).card = B.card * K.card := by
  rw [cylinder, Finset.card_image_of_injective _ (completeTuple_injective f),
    Finset.card_product]

theorem domain_eq_cylinder {S : TestSystem k} (Q : Relations S V) (f : Fin k)
    (hf : Avoids S f) :
    domain S Q = cylinder f (prefixDomain S Q f hf) Finset.univ := by
  ext x
  simp only [mem_domain, mem_cylinder, Finset.mem_univ, true_and, mem_prefixDomain]

theorem card_domain_eq {S : TestSystem k} (Q : Relations S V) (f : Fin k)
    (hf : Avoids S f) :
    (domain S Q).card = Fintype.card V * (prefixDomain S Q f hf).card := by
  rw [domain_eq_cylinder Q f hf, card_cylinder, Finset.card_univ]

theorem filter_domain_free {S : TestSystem k} (Q : Relations S V) (f : Fin k)
    (hf : Avoids S f) (B : Finset V) :
    (domain S Q).filter (fun x => x f ∈ B) = cylinder f (prefixDomain S Q f hf) B := by
  ext x
  simp only [Finset.mem_filter, domain_eq_cylinder Q f hf, mem_cylinder,
    Finset.mem_univ, true_and]
  exact and_comm

theorem card_filter_domain_free {S : TestSystem k} (Q : Relations S V) (f : Fin k)
    (hf : Avoids S f) (B : Finset V) :
    ((domain S Q).filter (fun x => x f ∈ B)).card =
      B.card * (prefixDomain S Q f hf).card := by
  rw [filter_domain_free Q f hf B, card_cylinder]

end Finite

section VertexMaps

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Pull each test relation back along a vertex map. -/
def Relations.pull {S : TestSystem k} (Q : Relations S V) (e : W → V) :
    Relations S W := fun U => Finset.univ.filter fun x => (e ∘ x) ∈ Q U

omit [Fintype V] [DecidableEq W] in
@[simp] theorem mem_pull {S : TestSystem k} (Q : Relations S V) (e : W → V)
    (U : S) (x : U.val → W) : x ∈ Q.pull e U ↔ (e ∘ x) ∈ Q U := by
  simp [Relations.pull]

@[simp] theorem mem_domain_pull {S : TestSystem k} (Q : Relations S V)
    (e : W → V) (x : Fin k → W) :
    x ∈ domain S (Q.pull e) ↔ (e ∘ x) ∈ domain S Q := by
  simp only [mem_domain, mem_pull, Function.comp_def]

/-- Push each relation through an injective vertex map. -/
def Relations.push {S : TestSystem k} (Q : Relations S W) (e : W ↪ V) :
    Relations S V := fun U => (Q U).image fun x => e ∘ x

omit [Fintype V] [Fintype W] [DecidableEq W] in
@[simp] theorem mem_push {S : TestSystem k} (Q : Relations S W) (e : W ↪ V)
    (U : S) (x : U.val → W) : (e ∘ x) ∈ Q.push e U ↔ x ∈ Q U := by
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
    have hyx : y = x := funext fun i => e.injective (congrFun he i)
    exact hyx ▸ hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

@[simp] theorem mem_domain_push {S : TestSystem k} (Q : Relations S W)
    (e : W ↪ V) (x : Fin k → W) :
    (e ∘ x) ∈ domain S (Q.push e) ↔ x ∈ domain S Q := by
  simp only [mem_domain]
  exact forall_congr' fun U => mem_push Q e U (fun i => x i.val)

theorem prefixDomain_push {S : TestSystem k} (Q : Relations S W) (e : W ↪ V)
    (f : Fin k) (hf : Avoids S f) (hc : CoversOthers S f) :
    prefixDomain S (Q.push e) f hf =
      (prefixDomain S Q f hf).image (fun x => e ∘ x) := by
  ext x
  constructor
  · intro hx
    have hx' := mem_prefixDomain.mp hx
    have hrange (i : OtherPositions f) : ∃ w : W, e w = x i := by
      obtain ⟨U, hU, hi⟩ := hc i
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (hx' ⟨U, hU⟩)
      exact ⟨y ⟨i.val, hi⟩, congrFun hy ⟨i.val, hi⟩⟩
    choose y hy using hrange
    have heq : e ∘ y = x := funext hy
    refine Finset.mem_image.mpr ⟨y, ?_, heq⟩
    apply mem_prefixDomain.mpr
    intro U
    apply (mem_push Q e U _).mp
    convert hx' U using 1
    funext i
    exact hy _
  · rintro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    apply mem_prefixDomain.mpr
    intro U
    exact (mem_push Q e U _).mpr (mem_prefixDomain.mp hy U)

theorem card_prefixDomain_push {S : TestSystem k} (Q : Relations S W) (e : W ↪ V)
    (f : Fin k) (hf : Avoids S f) (hc : CoversOthers S f) :
    (prefixDomain S (Q.push e) f hf).card = (prefixDomain S Q f hf).card := by
  rw [prefixDomain_push Q e f hf hc]
  apply Finset.card_image_of_injective
  intro x y h
  funext i
  exact e.injective (congrFun h i)

/-- In the pushed domain, requiring the free value to lie in the image recovers
exactly the old test domain. -/
theorem filter_domain_push {S : TestSystem k} (Q : Relations S W) (e : W ↪ V)
    (f : Fin k) (hf : Avoids S f) (hc : CoversOthers S f) :
    (domain S (Q.push e)).filter (fun x => x f ∈ Finset.univ.image e) =
      (domain S Q).image (fun x => e ∘ x) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxd, hxf⟩ := Finset.mem_filter.mp hx
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hxf
    have hxp : (fun i : OtherPositions f => x i.val) ∈
        prefixDomain S (Q.push e) f hf := by
      rw [domain_eq_cylinder _ f hf] at hxd
      exact (mem_cylinder.mp hxd).2
    rw [prefixDomain_push Q e f hf hc] at hxp
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hxp
    refine Finset.mem_image.mpr ⟨completeTuple f y w, ?_, ?_⟩
    · rw [domain_eq_cylinder Q f hf]
      simpa using hy
    · funext i
      by_cases hi : i = f
      · simpa [hi] using hw
      · simpa [completeTuple, hi] using congrFun he ⟨i, hi⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨(mem_domain_push Q e y).mpr hy, ?_⟩
    exact Finset.mem_image.mpr ⟨y f, Finset.mem_univ _, rfl⟩

end VertexMaps

end SingletonTransfer.TestSystem
