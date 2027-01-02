import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Invert
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CutBound
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_03

namespace PC2D1.FND04.ProofHeight
open FirstOrder PC2D1.FND04.FOL Sequents CutElim OneCut
universe u v
variable {L : Language.{u,v}} [DecidableEq (Pure L)]

theorem inversion : Expected.inversion.{u,v} :=
  ⟨@Invert.lkConjL.{u,v},
   @Invert.lkConjR.{u,v},
   @Invert.lkDisjL.{u,v},
   @Invert.lkDisjR.{u,v},
   @Invert.lkImpL.{u,v},
   @Invert.lkImpR.{u,v},
   @Invert.lkAllL.{u,v},
   @Invert.lkAllR.{u,v},
   @Invert.lkExL.{u,v},
   @Invert.lkExR.{u,v},
   @Invert.ljConjL.{u,v},
   @Invert.ljConjR.{u,v},
   @Invert.ljDisjL.{u,v},
   @Invert.ljImpL.{u,v},
   @Invert.ljImpR.{u,v},
   @Invert.ljAllL.{u,v},
   @Invert.ljAllR.{u,v},
   @Invert.ljExL.{u,v}⟩

theorem recursive : Computable₂ bound := by
  apply Computable.nat_rec (h := fun a : Nat × Nat => fun b : Nat × Nat =>
    1 + b.2 + budget a.1 (2*b.2)) Computable.snd (Computable.const 0)
  exact (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const 1) (Computable.snd.comp Computable.snd))
    (CutBound.recursive.comp (Computable.fst.comp Computable.fst)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (Computable.snd.comp Computable.snd)))).to₂

theorem bound_succ (r n : Nat) :
    bound r (n+1) = 1 + bound r n + budget r (2 * bound r n) := rfl

theorem bound_mono (r : Nat) : Monotone (bound r) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [bound_succ]
  omega

private theorem unary {r a m : Nat} (ha : a ≤ bound r m) :
    a + 1 ≤ bound r (m+1) := by
  rw [bound_succ]
  omega

private theorem binary {r a b m n : Nat}
    (ha : a ≤ bound r m) (hb : b ≤ bound r n) :
    max a b + 1 ≤ bound r (max m n + 1) :=
  unary (max_le (ha.trans (bound_mono r (le_max_left m n)))
    (hb.trans (bound_mono r (le_max_right m n))))

private theorem combine {r d a b m n c : Nat}
    (hd : d ≤ r) (ha : a ≤ bound r m) (hb : b ≤ bound r n)
    (hc : c ≤ budget d (a+b)) : c ≤ bound r (max m n + 1) := by
  have h₁ := ha.trans (bound_mono r (le_max_left m n))
  have h₂ := hb.trans (bound_mono r (le_max_right m n))
  rw [bound_succ]
  exact hc.trans (((CutBound.rankMono (a+b)) hd).trans
    (((CutBound.heightStrict r).monotone (show a+b ≤ 2 * bound r (max m n) by omega)).trans
      (Nat.le_add_left _ _)))

theorem runK_height {Γ Δ : Context L} (p : LK true Γ Δ) (r : Nat)
    (w : LKFree Γ Δ) (hr : rankK p ≤ r) (hw : RunK p w) :
    w.height ≤ bound r p.height := by
  induction p with
  | leaf h =>
    rw [RunK] at hw
    subst w
    exact le_rfl
  | conjL _ p ih | allL _ _ p ih | exL _ _ _ p ih
  | disjR _ p ih | impR _ p ih | allR _ _ _ p ih | exR _ _ p ih =>
    rw [RunK] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rw [rankK] at hr
    rw [LK.height, LK.height]
    exact unary (ih x hr hx)
  | conjR _ p q ih jh | disjL _ p q ih jh | impL _ p q ih jh =>
    rw [RunK] at hw
    obtain ⟨x, y, hx, hy, rfl⟩ := hw
    rw [rankK, max_le_iff] at hr
    rw [LK.height, LK.height]
    exact binary (ih x hr.1 hx) (jh y hr.2 hy)
  | cut _ D p q ih jh =>
    rw [RunK] at hw
    obtain ⟨x, y, hx, hy, step⟩ := hw
    rw [rankK, max_le_iff, max_le_iff] at hr
    rw [LK.height]
    exact combine hr.1 (ih x hr.2.1 hx) (jh y hr.2.2 hy) step

theorem boundedK : Expected.boundedK.{u,v} := by
  intro L inst Γ target p r hr
  obtain ⟨w, hw⟩ := eliminateK p
  exact ⟨w, hw, runK_height p r w hr hw⟩

theorem runJ_height {Γ : Context L} {C : Pure L} (p : LJ true Γ C) (r : Nat)
    (w : LJFree Γ C) (hr : rankJ p ≤ r) (hw : RunJ p w) :
    w.height ≤ bound r p.height := by
  induction p with
  | leaf h =>
    rw [RunJ] at hw
    subst w
    exact le_rfl
  | conjL _ p ih | allL _ _ p ih | exL _ _ _ p ih
  | disjR₁ p ih | disjR₂ p ih | impR p ih | allR _ _ p ih | exR _ p ih =>
    rw [RunJ] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rw [rankJ] at hr
    rw [LJ.height, LJ.height]
    exact unary (ih x hr hx)
  | conjR p q ih jh | disjL _ p q ih jh | impL _ p q ih jh =>
    rw [RunJ] at hw
    obtain ⟨x, y, hx, hy, rfl⟩ := hw
    rw [rankJ, max_le_iff] at hr
    rw [LJ.height, LJ.height]
    exact binary (ih x hr.1 hx) (jh y hr.2 hy)
  | cut _ D p q ih jh =>
    rw [RunJ] at hw
    obtain ⟨x, y, hx, hy, step⟩ := hw
    rw [rankJ, max_le_iff, max_le_iff] at hr
    rw [LJ.height]
    exact combine hr.1 (ih x hr.2.1 hx) (jh y hr.2.2 hy) step

theorem boundedJ : Expected.boundedJ.{u,v} := by
  intro L inst Γ target p r hr
  obtain ⟨w, hw⟩ := eliminateJ p
  exact ⟨w, hw, runJ_height p r w hr hw⟩

end PC2D1.FND04.ProofHeight
