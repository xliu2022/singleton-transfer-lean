module

public import SingletonTransfer.Density.Clique
public import SingletonTransfer.Regularity.Relative
public meta import SingletonTransfer.Density.Clique
public meta import SingletonTransfer.Regularity.Relative

/-!
Boundary checks for actual ordered versus unordered counts. In the 3-uniform
singleton test, the domain contains 27 tuples but only six ordered edges.
Nullary relations and empty vertex types retain their correct one-tuple case.
The evaluations and the kernel-checked assertions are kept separate.
-/

@[expose] public section

open SingletonTransfer

namespace Phase14FiniteChecks

def completeGraph (k n : ℕ) : KGraph k (Fin n) where
  edges := Finset.univ.powersetCard k
  uniform := fun _ he => (Finset.mem_powersetCard.mp he).2

def cliqueCounts (k r n : ℕ) : ℕ × ℕ × ℕ :=
  let L := completeGraph r n
  let G := completeGraph k n
  ((TestSystem.domain (TestSystem.layer k r) (L.cliqueTests k)).card,
    TestSystem.edgeCount G (TestSystem.layer k r) (L.cliqueTests k),
    (L.cliqueGraph k).edges.card)

-- Repeated tuples survive the singleton tests but not the pair tests.
#eval (cliqueCounts 3 1 3, cliqueCounts 3 2 3)

example : cliqueCounts 3 1 3 = (27, 6, 1) := by decide
example : cliqueCounts 3 2 3 = (6, 6, 1) := by decide

-- A present nullary edge allows every tuple; an absent one excludes all.
#eval (cliqueCounts 3 0 3,
  (TestSystem.domain (TestSystem.layer 3 0)
    ((KGraph.empty 0 (Fin 3)).cliqueTests 3)).card)

example : cliqueCounts 3 0 3 = (27, 6, 1) := by decide
example : (TestSystem.domain (TestSystem.layer 3 0)
    ((KGraph.empty 0 (Fin 3)).cliqueTests 3)).card = 0 := by decide

-- Empty tuples and vacuous lower tests are retained, including r > k.
#eval (cliqueCounts 0 0 0, cliqueCounts 0 1 0, cliqueCounts 1 2 1)

example : cliqueCounts 0 0 0 = (1, 1, 1) := by decide
example : cliqueCounts 0 1 0 = (1, 1, 1) := by decide
example : cliqueCounts 1 2 1 = (1, 1, 1) := by decide

example :
    TestSystem.edgeCount (completeGraph 3 3) (TestSystem.layer 3 1)
      ((completeGraph 1 3).cliqueTests 3) =
        Nat.factorial 3 * ((completeGraph 3 3).cliqueRestriction
          (completeGraph 1 3)).edges.card :=
  KGraph.edgeCount_cliqueTests _ _

example {G : KGraph 3 (Fin 7)} {d η : ℝ}
    (hG : G.TestDense (TestSystem.completeLayer 3) d η) (hd : 0 ≤ d) :
    G.CliqueDense 1 d (η / 6) := by
  have h := hG.cliqueDense hd
  norm_num [Nat.factorial] at h
  exact h

open Regularity

example : relativeDensity ({0} : Finset (Fin 2)) ∅ = 0 := by simp

example : relativeDensity ({0} : Finset (Fin 2)) Finset.univ = 1 / 2 := by
  norm_num [relativeDensity, Fin.sum_univ_succ]

example : discrepancy ({0} : Finset (Fin 2)) ∅ (1 / 2) = 0 := by
  simp [discrepancy]

-- The square-loss conversion is checked with the actual two-point relation.
example : RegularOn ({0} : Finset (Fin 2)) Finset.univ
    (fun _ => True) (1 / 2) (1 / 2) := by
  intro B _ _ _
  apply abs_le.mpr
  have hlo := relativeDensity_nonneg ({0} : Finset (Fin 2)) B
  have hhi := relativeDensity_le_one ({0} : Finset (Fin 2)) B
  constructor <;> linarith

end Phase14FiniteChecks
