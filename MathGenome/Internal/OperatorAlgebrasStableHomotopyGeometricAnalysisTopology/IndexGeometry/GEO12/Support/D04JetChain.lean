import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.D04JetChain

open scoped ContDiff
namespace IndexGeometry.GEO12.D04JetChain

variable {n : ℕ} {L : X n × X n → X n} {C : Fin n → X n × X n → X n}
  {p : X n × X n}

private theorem row_smooth (m : X n) (j : Fin n) (hL : ContDiffAt ℝ ∞ L p)
    (hC : ∀ k, ContDiffAt ℝ ∞ (C k) p) :
    ContDiffAt ℝ ∞ (row L C j) (p, m) := by
  have hd := hL.fderiv_right (m := ∞) (by simp)
  exact (hd.comp (p, m) contDiffAt_fst).clm_apply
    (contDiffAt_const.prodMk (contDiffAt_snd.sub ((hC j).comp (p, m) contDiffAt_fst)))

theorem P_smooth : Spec.P_smooth := by
  intro n L C p N j hL hC
  have hm : ContDiffAt ℝ ∞ (fun z : (X n × X n) × Gradient n => (z.1, z.2 j)) (p, N) := by
    fun_prop
  exact (row_smooth (N j) j hL hC).comp (p, N) hm

theorem R_smooth : Spec.R_smooth := by
  intro n L C p N B i j hL hC
  let z := (p, N, B)
  have hm : ContDiffAt ℝ ∞ (fun t : (X n × X n) × Gradient n × X n =>
      (t.1, t.2.1 j)) z := by fun_prop
  have hw : ContDiffAt ℝ ∞ (fun t : (X n × X n) × Gradient n × X n =>
      w C i t.1 t.2.1) z := by
    unfold w
    exact ContDiffAt.sub (by fun_prop) ((hC i).comp z contDiffAt_fst)
  have hd := (row_smooth (N j) j hL hC).fderiv_right (m := ∞) (by simp)
  exact (hd.comp z hm).clm_apply ((contDiffAt_const.prodMk hw).prodMk contDiffAt_snd.snd)

theorem first_chain : Spec.first_chain := by
  intro n L C V A q j hL _ hV _ hw
  have hv := (hasFDerivAt_id (𝕜 := ℝ) q).prodMk
    (hV.differentiableAt (by simp)).hasFDerivAt
  have hd := (hL.differentiableAt (by simp)).hasFDerivAt.comp q hv
  refine (DFunLike.congr_fun hd.fderiv (e j)).trans ?_
  change fderiv ℝ L (q, V q) (e j, fderiv ℝ V q (e j)) = _
  rw [hw j]
  rfl

private theorem vertical (m S : X n) (j : Fin n) (hL : ContDiffAt ℝ ∞ L p)
    (hC : ∀ k, ContDiffAt ℝ ∞ (C k) p) :
    fderiv ℝ (row L C j) (p, m) (0, S) = J L p S := by
  have hd := (hL.differentiableAt (by simp)).hasFDerivAt
  have hr := ((row_smooth m j hL hC).differentiableAt (by simp)).hasFDerivAt
  have hv := hr.comp m ((hasFDerivAt_const (𝕜 := ℝ) p m).prodMk (hasFDerivAt_id _))
  have ht := (fderiv ℝ L p).hasFDerivAt.comp m
    ((hasFDerivAt_const (𝕜 := ℝ) (e j) m).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) m).sub_const (C j p)))
  have hj := hd.comp p.2 ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id _))
  exact (DFunLike.congr_fun (hv.unique ht) S).trans (DFunLike.congr_fun hj.fderiv.symm S)

theorem second_chain : Spec.second_chain := by
  intro n L C V A q i j S B hL hC hV hA hw hsum
  have ha : ContDiffAt ℝ ∞ (fun y => A y j) q := by fun_prop
  have hv := ((hasFDerivAt_id (𝕜 := ℝ) q).prodMk
    (hV.differentiableAt (by simp)).hasFDerivAt).prodMk
      (ha.differentiableAt (by simp)).hasFDerivAt
  have hr := ((row_smooth (A q j) j hL hC).differentiableAt (by simp)).hasFDerivAt
  refine (DFunLike.congr_fun (hr.comp q hv).fderiv (e i)).trans ?_
  change fderiv ℝ (row L C j) ((q, V q), A q j)
    ((e i, fderiv ℝ V q (e i)), fderiv ℝ (fun y => A y j) q (e i)) = _
  rw [hw i, hsum]
  let d := (e i, w C i (q, V q) (A q))
  have split : (d, S + B) = ((0 : X n × X n), S) + (d, B) := by simp
  rw [split, map_add, vertical _ _ _ hL hC]
  rfl

end IndexGeometry.GEO12.D04JetChain
