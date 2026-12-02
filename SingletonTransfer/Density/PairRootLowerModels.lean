module

public import SingletonTransfer.Constructions.PairRootJoinFreeness
public import SingletonTransfer.Density.DirectedJoinLower

/-! Rounded directed joins provide actual avoiding models for the original pair-root condition. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.DirectedDensity

open Palette

universe u v w
variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]
  {W : Type w} [Fintype W] [DecidableEq W]

theorem realizable_below_psi_of_pairRootDichotomy
    (F : ∀ i, KGraph 3 (C i)) (H : KGraph 3 W) (q : ℕ)
    (hlabels : KGraph.pairRootDichotomy F H q)
    {a b : ℝ} (ha : admissible (FaceFamily.palette F) a) (hb : b < psi q a) :
    realizable (FaceFamily.palette (fun _ : Unit => H)) b := by
  classical
  intro N
  let s := Finset.univ.sup (fun i => (Fintype.card (C i)).choose 2)
  obtain ⟨K,hK⟩ := exists_nat_ge (2/(psi q a-b))
  obtain ⟨n,hn,P,hR,hfree,hP⟩ := ha.2.2 (N+K+s+1)
  have hnpos : 0 < n := by omega
  let instFin : Nonempty (Fin n) := ⟨⟨0,hnpos⟩⟩
  let t := ⌊(1-a)*(n : ℝ)⌋₊
  let G := DirectedJoin.relation P q t
  let m := Fintype.card (DirectedJoin.Vertex (Fin n) q t)
  let e := (Fintype.equivFin (DirectedJoin.Vertex (Fin n) q t)).symm
  have hnm : n ≤ m := by
    dsimp [m]
    rw [DirectedJoin.vertex_card,Fintype.card_fin]
    omega
  have hgapm : 2 ≤ (psi q a-b)*m := by
    have hbound := hK.trans (Nat.cast_le.mpr (show K ≤ m by omega))
    have hh := (div_le_iff₀ (sub_pos.mpr hb)).mp hbound
    simpa only [mul_comm] using hh
  have hG : G.HasMinCodegree (psi q a*m-2) := by
    apply DirectedJoin.hasMinCodegree_rounded P q t ha.2.1
      (by simpa only [Fintype.card_fin] using hP)
    · simpa only [Fintype.card_fin] using
        Nat.floor_le (mul_nonneg (sub_nonneg.mpr ha.2.1) (Nat.cast_nonneg n (α := ℝ)))
    · simpa only [Fintype.card_fin] using (Nat.sub_one_lt_floor ((1-a)*(n : ℝ))).le
  have hGb : G.HasMinCodegree (b*m) := hG.mono (by nlinarith only [hgapm])
  refine ⟨m,by omega,G.clone e,(DirectedJoin.rainbow P q t hR).clone e,?_,hGb.cloneEquiv e⟩
  intro j hj
  obtain ⟨f⟩ := hj
  have hsize (i : ι) : (Fintype.card (C i)).choose 2 ≤ Fintype.card (Fin n) := by
    have hh : (Fintype.card (C i)).choose 2 ≤ s :=
      Finset.le_sup (f := fun i => (Fintype.card (C i)).choose 2) (Finset.mem_univ i)
    simp only [Fintype.card_fin]
    omega
  exact DirectedJoin.free_face_of_pairRootDichotomy F (H.relabel j.2)
    (hlabels.relabel j.2) P t hfree hsize ⟨(cloneEmbedding G e.toEmbedding).comp f⟩

end SingletonTransfer.DirectedDensity
