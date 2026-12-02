module

public import SingletonTransfer.Hypergraph.GeneralCodegreeClone
public import SingletonTransfer.Density.SamplingPrefixExistence
public import SingletonTransfer.Density.SamplingPrefixParameters

/-! Actual induced hypergraph samples from a small exceptional set of low-degree prefixes. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open TestSystem SamplingProbability
open Finset

universe u
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]

theorem sample_of_prefix_budget (G : KGraph k V) (f : Fin k) (m : ℕ)
    {a ε δ : ℝ} (ha1 : a ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    (hm : 4*((k-1 : ℕ)+1 : ℝ)/ε ≤ m)
    (hbad : finiteProb (fun x : OtherPositions f → V =>
      ¬ a*Fintype.card V ≤ (G.completions f x).card) ≤ δ)
    (hbudget : (m : ℝ)^2/Fintype.card V + (m : ℝ)^(k-1)*
      (δ+Real.exp (-ε^2*(m : ℝ)/2)) < 1) :
    ∃ g : Fin m ↪ V, (G.clone g).HasMinCodegree ((a-ε)*m) := by
  classical
  have hm' : 4*((Fintype.card (OtherPositions f) : ℝ)+1)/ε ≤ m := by
    simpa only [card_otherPositions] using hm
  have hb' : (m : ℝ)^2/Fintype.card V +
      (Fintype.card Unit : ℝ)*(m : ℝ)^Fintype.card (OtherPositions f)*
        (δ+Real.exp (-ε^2*(m : ℝ)/2)) < 1 := by
    simpa only [Fintype.card_unique,Nat.cast_one,one_mul,card_otherPositions] using hbudget
  obtain ⟨g,hg⟩ := exists_injective_prefix_sample
    (fun _ : Unit => G.completions f)
    (fun _ : Unit => fun x => a*Fintype.card V ≤ (G.completions f x).card) m
    ha1 hε hε1 hδ hm' (fun _ _ h => h) (fun _ => by
      convert hbad using 1; exact finiteProb_instances _ _ _ _ _) hb'
  refine ⟨g,(hasMinCodegree_iff_completions _ f _).mpr ?_⟩
  intro x hx
  let e : OtherPositions f ↪ Fin m := ⟨x,hx⟩
  have h := hg () e
  have hcount := remaining_count_le e (g : Fin m → V)
    (fun v => v ∈ G.completions f (g ∘ x))
  rw [completions_clone]
  apply h.trans
  exact_mod_cast (show outsideHits e g (G.completions f) ≤ _ from by
    convert hcount using 1
    unfold outsideHits
    apply congrArg Finset.card
    ext j
    simp only [mem_filter,mem_univ,true_and,Function.comp_def,e,
      Function.Embedding.coeFn_mk])

theorem minCodegree_bad_prefix_bound (G : KGraph k V) (f : Fin k) {a : ℝ}
    (hG : G.HasMinCodegree (a*Fintype.card V)) :
    finiteProb (fun x : OtherPositions f → V =>
      ¬ a*Fintype.card V ≤ (G.completions f x).card) ≤
      ((k-1 : ℕ) : ℝ)^2/Fintype.card V := by
  classical
  have hmono : finiteProb (fun x : OtherPositions f → V =>
      ¬ a*Fintype.card V ≤ (G.completions f x).card) ≤
      finiteProb (fun x : OtherPositions f → V => ¬ Function.Injective x) := by
    apply finiteProb_mono
    intro x hx hi
    exact hx ((hasMinCodegree_iff_completions G f _).mp hG x hi)
  have h := finiteProb_noninjective_le (J := OtherPositions f) (V := V)
  simp only [card_otherPositions] at h
  exact hmono.trans (by convert h using 1; exact finiteProb_instances _ _ _ _ _)

end SingletonTransfer.KGraph
