module

public import SingletonTransfer.Density.TestReduction

/-! Coordinate permutations biject actual test domains and preserve unordered host edges. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

namespace TestSystem

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def permute (σ : Equiv.Perm (Fin k)) (S : TestSystem k) : TestSystem k :=
  S.image fun U => U.image σ

@[simp] theorem permute_symm (σ : Equiv.Perm (Fin k)) (S : TestSystem k) :
    permute σ.symm (permute σ S) = S := by
  simp [permute,Finset.image_image,Function.comp_def]

def Relations.permute {S : TestSystem k} (Q : Relations S V) (σ : Equiv.Perm (Fin k)) :
    Relations (TestSystem.permute σ S) V := by
  classical
  exact fun W => Finset.univ.filter fun y => ∀ U : S, ∀ h : U.val.image σ = W.val,
    (fun i : U.val => y ⟨σ i.val,h ▸ Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩) ∈ Q U

theorem mem_domain_permute {S : TestSystem k} (Q : Relations S V) (σ : Equiv.Perm (Fin k))
    (x : Fin k → V) :
    x ∈ domain (permute σ S) (Q.permute σ) ↔ x ∘ σ ∈ domain S Q := by
  classical
  simp only [mem_domain,Relations.permute,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hx U
    exact hx ⟨U.val.image σ,Finset.mem_image.mpr ⟨U.val,U.property,rfl⟩⟩ U rfl
  · intro hx W U h
    exact hx U

theorem card_domain_permute {S : TestSystem k} (Q : Relations S V) (σ : Equiv.Perm (Fin k)) :
    (domain (permute σ S) (Q.permute σ)).card = (domain S Q).card := by
  apply Finset.card_bij (fun x _ => x ∘ σ)
  · intro x hx
    exact (mem_domain_permute Q σ x).mp hx
  · intro x _ y _ h
    funext i
    have hi := congrFun h (σ.symm i)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hi
  · intro y hy
    have he : (y ∘ σ.symm) ∘ σ = y := by funext i; simp
    refine ⟨y ∘ σ.symm,?_,he⟩
    exact (mem_domain_permute Q σ _).mpr (by simpa only [he] using hy)

theorem edgeCount_permute (G : KGraph k V) {S : TestSystem k}
    (Q : Relations S V) (σ : Equiv.Perm (Fin k)) :
    edgeCount G (permute σ S) (Q.permute σ) = edgeCount G S Q := by
  apply Finset.card_bij (fun x _ => x ∘ σ)
  · intro x hx
    obtain ⟨hxd,hxe⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(mem_domain_permute Q σ x).mp hxd,
      by simpa only [KGraph.mem_toPalette,KGraph.tupleEdge_comp_perm] using hxe⟩
  · intro x _ y _ h
    funext i
    have hi := congrFun h (σ.symm i)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hi
  · intro y hy
    obtain ⟨hyd,hye⟩ := Finset.mem_filter.mp hy
    have he : (y ∘ σ.symm) ∘ σ = y := by funext i; simp
    refine ⟨y ∘ σ.symm,Finset.mem_filter.mpr ⟨?_,?_⟩,he⟩
    · exact (mem_domain_permute Q σ _).mpr (by simpa only [he] using hyd)
    · simpa only [KGraph.mem_toPalette,KGraph.tupleEdge_comp_perm] using hye

end TestSystem

namespace KGraph

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

theorem TestDense.of_permute {G : KGraph k V} {S : TestSystem k} {d η : ℝ}
    (σ : Equiv.Perm (Fin k)) (hG : G.TestDense (S.permute σ) d η) : G.TestDense S d η := by
  intro Q
  have h := hG (Q.permute σ)
  rwa [TestSystem.card_domain_permute,TestSystem.edgeCount_permute] at h

theorem TestDense.permute {G : KGraph k V} {S : TestSystem k} {d η : ℝ}
    (hG : G.TestDense S d η) (σ : Equiv.Perm (Fin k)) : G.TestDense (S.permute σ) d η := by
  apply TestDense.of_permute σ.symm
  simpa only [TestSystem.permute_symm] using hG

theorem testDense_iff_permute (G : KGraph k V) (S : TestSystem k)
    (σ : Equiv.Perm (Fin k)) (d η : ℝ) :
    G.TestDense S d η ↔ G.TestDense (S.permute σ) d η :=
  ⟨fun h => h.permute σ,TestDense.of_permute σ⟩

end KGraph

namespace TestDensity

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}

theorem density_eq_permute (F : ∀ i, KGraph k (C i)) (S : TestSystem k)
    (σ : Equiv.Perm (Fin k)) : density F S = density F (S.permute σ) :=
  density_eq_of_testDense_iff F S (S.permute σ)
    (fun _ G d η _ => G.testDense_iff_permute S σ d η)

end TestDensity
end SingletonTransfer
