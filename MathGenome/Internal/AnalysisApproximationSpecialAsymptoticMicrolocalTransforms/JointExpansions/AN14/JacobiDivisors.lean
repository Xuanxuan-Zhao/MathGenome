import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.JacobiDivisors
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.RectanglePeriods
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_WEIERSTRASS

open Complex D12Complex.Ch22 D12Complex.TorusSurface
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.HalfPeriodValues (branchValue halfPeriod)
open scoped Classical
namespace JointExpansions.AN14

lemma branchDifferenceOrder {u v : ℂ} (hu : u ≠ 0) (hv : 0 < (v/u).im)
    (i : Fin 3) (z : ℂ) :
    meromorphicOrderAt (fun w => weierstrassP u v w - branchValue u v i) z =
      if projection u v z = 0 then -2
      else if projection u v z = projection u v (halfPeriod u v i) then 2 else 0 := by
  let L := WeierstrassSeries.periodPair hu hv
  have hp : Periodic u v (weierstrassP u v) := fun a l hl =>
    L.weierstrassP_add_coe a ⟨l,hl⟩
  split
  next h =>
    have hz := (HalfPeriodValues.projection_zero_iff _).mp h
    change meromorphicOrderAt (fun w => L.weierstrassP w - branchValue u v i) z = _
    rw [(D12Complex.DivisorDegree.pole_order_sub_const (L.meromorphic_weierstrassP z)
      (branchValue u v i)).2
      (by rw [L.order_weierstrassP z hz]; exact WithTop.coe_lt_coe.mpr (by norm_num)),
      L.order_weierstrassP z hz]
  next h =>
    have hz := mt (HalfPeriodValues.projection_zero_iff _).mpr h
    split
    next he =>
      have per : Periodic u v (fun w => weierstrassP u v w - branchValue u v i) :=
        fun a l hl => congrArg (· - branchValue u v i) (hp a l hl)
      have ho := D12Complex.EllipticResidueSum.order_translation per
        (halfPeriod u v i) (z - halfPeriod u v i) ((projection_eq_iff _ _).mp he)
      rw [add_sub_cancel] at ho
      exact ho.trans (HalfPeriodValues.double_zeros u v hu hv i)
    next he =>
      have ha : AnalyticAt ℂ (fun w => weierstrassP u v w - branchValue u v i) z :=
        (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
      have hn : weierstrassP u v z ≠ branchValue u v i := by
        intro eq
        have hc := WeierstrassEquations.first_equation u v hu hv z hz
        rw [eq, HalfPeriodValues.branch_roots hu hv i] at hc
        obtain ⟨j,hj⟩ := (HalfPeriodValues.zeros u v hu hv z hz).mp (eq_zero_of_pow_eq_zero hc)
        have eji : j = i := HalfPeriodValues.distinct_values u v hu hv
          ((periodic_eq_of_projection_eq hp hj).symm.trans eq)
        exact he (eji ▸ hj)
      rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hn)]
      simp

theorem jacobiDivisors : Specs.JointExpansions.AN14.jacobiDivisors := by
  intro m hm
  let a := Specs.JointExpansions.AN14.Legendre.K m
  let b := Specs.JointExpansions.AN14.Legendre.K (1-m)
  let u := 2 * (a : ℂ)
  let v := 2 * I * b
  obtain ⟨ha,hb,_⟩ := rectangleNormalization.2 m hm
  change 0 < a at ha
  change 0 < b at hb
  have hu : u ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr ha.ne')
  have hv : 0 < (v/u).im := by
    rw [show u = ((2*a : ℝ) : ℂ) by simp [u], div_ofReal_im]
    simp [v]
    positivity
  let L := WeierstrassSeries.periodPair hu hv
  let F := fun i z => weierstrassP u v z - branchValue u v i
  let q := projection u v
  let h := fun i => q (halfPeriod u v i)
  have hn (i : Fin 3) : h i ≠ 0 := fun e =>
    (HalfPeriodValues.classes u v hu hv).2.1 i ((HalfPeriodValues.projection_zero_iff _).mp e)
  have mer (i : Fin 3) : Meromorphic (F i) := fun z =>
    (L.meromorphic_weierstrassP z).sub analyticAt_const.meromorphicAt
  have ord (i : Fin 3) (z : ℂ) : meromorphicOrderAt (F i) z =
      if q z = 0 then -2 else if q z = h i then 2 else 0 :=
    branchDifferenceOrder hu hv i z
  have ratio (i : Fin 3) (hi : i ≠ 1) :
      Meromorphic (F i / F 1) ∧ ∀ z, meromorphicOrderAt (F i / F 1) z =
        if q z = h 1 then -2 else if q z = h i then 2 else 0 := by
    refine ⟨fun z => (mer i z).div (mer 1 z), fun z => ?_⟩
    rw [meromorphicOrderAt_div (mer i z) (mer 1 z), ord, ord]
    by_cases hz : q z = 0
    · simp [hz, (hn i).symm, (hn 1).symm]
    by_cases he : q z = h 1
    · have ne : q z ≠ h i := fun e => hi ((HalfPeriodValues.classes u v hu hv).1
        (e.symm.trans he))
      simp [hn 1, he, show h 1 ≠ h i from he ▸ ne]
    simp [hz, he]
  refine ⟨?_, ratio 0 (by decide), ratio 2 (by decide)⟩
  simp only [one_div]
  refine ⟨fun z => (mer 1 z).inv, fun z => ?_⟩
  change meromorphicOrderAt (F 1)⁻¹ z =
    if q z = h 1 then -2 else if q z = 0 then 2 else 0
  rw [meromorphicOrderAt_inv, ord]
  by_cases hz : q z = 0
  · simp [hz, (hn 1).symm]
  by_cases he : q z = h 1
  · simp [he, hn 1]
  simp [hz, he]

end JointExpansions.AN14
