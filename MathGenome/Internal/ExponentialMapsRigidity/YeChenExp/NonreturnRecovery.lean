import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NonreturnRecovery
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NonreturnCharts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLogDeriv
import Batteries.Tactic.OpenPrivate

noncomputable section

open Function Set
open scoped ENNReal

namespace YeChenExp

open Specs.YeChenExp.NonreturnRecovery (IsNonreturnChart)

open private leftHalfPlane_convex leftHalfPlane_open leftHalfPlane_distance_neg_le
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHorizontal

private theorem exp_neg_two_log {N : ℝ} (hN : 0 < N) :
    Real.exp (-2 * Real.log N) = N⁻¹ ^ 2 := by
  rw [show -2 * Real.log N = -(Real.log N + Real.log N) by ring,
    Real.exp_neg, Real.exp_add, Real.exp_log hN, mul_inv, pow_two]

/-- Take the infimum of the path bounds before passing from logarithms to moduli. -/
private theorem leftHalfPlane_norm_lower {g : ℂ → ℂ} {N : ℝ} (hN : 1 < N)
    (hg : UnivalentOn leftHalfPlane g) (hzero : 0 ∉ g '' leftHalfPlane) :
    N⁻¹ ^ 2 * ‖g (-1)‖ ≤ ‖g (-(N : ℂ))‖ := by
  have hNpos : 0 < N := zero_lt_one.trans hN
  have hx : (-1 : ℂ) ∈ leftHalfPlane := by
    change (-1 : ℂ).re < 0
    norm_num
  have hy : -(N : ℂ) ∈ leftHalfPlane := by
    change (-(N : ℂ)).re < 0
    simpa using neg_neg_of_pos hNpos
  have hsc : IsSimplyConnected leftHalfPlane := by
    change SimplyConnectedSpace leftHalfPlane
    let : ContractibleSpace leftHalfPlane := leftHalfPlane_convex.contractibleSpace ⟨-1, hx⟩
    infer_instance
  have hp : leftHalfPlane ≠ univ := by
    intro h
    have hz : (0 : ℂ) ∈ leftHalfPlane := h ▸ mem_univ 0
    exact lt_irrefl (0 : ℝ) hz
  have hpos {z : ℂ} (hz : z ∈ leftHalfPlane) : 0 < ‖g z‖ :=
    norm_pos_iff.mpr fun he => hzero ⟨z, hz, he⟩
  have hlog : ENNReal.ofReal |Real.log ‖g (-(N : ℂ))‖ - Real.log ‖g (-1)‖| ≤
      2 * hyperbolicDistance leftHalfPlane (-1) (-(N : ℂ)) := by
    change _ ≤ 2 * ⨅ p : {p : Path (-1 : ℂ) (-(N : ℂ)) //
        PiecewiseC1 p ∧ range p ⊆ leftHalfPlane}, hyperbolicLength leftHalfPlane p.val
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by simp)]
    exact le_iInf fun p => logModulus_path_bound p.val hsc hp hg hzero p.property.2 p.property.1
  have hlog := hlog.trans (mul_le_mul_right (leftHalfPlane_distance_neg_le hN.le) 2)
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hlog
  have hlog := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (Real.log_nonneg hN.le))).mp hlog
  have hbound := (abs_le.mp hlog).1
  rw [← neg_mul, ← Real.log_div (hpos hy).ne' (hpos hx).ne', ← Real.exp_le_exp,
    Real.exp_log (div_pos (hpos hy) (hpos hx)), exp_neg_two_log hNpos] at hbound
  exact (le_div_iff₀ (hpos hx)).mp hbound

theorem nonreturn_stretch_estimates :
    Specs.YeChenExp.NonreturnRecovery.nonreturn_stretch_estimates_type := by
  intro c x δ κ C N hN hC
  have hNpos : 0 < N := zero_lt_one.trans hN
  obtain ⟨hS, hh, hH, hB, _, hearlier, g, _, hpieces, hP⟩ := hC
  have hBpos : 0 < C.B := (Nat.cast_nonneg κ).trans_lt hB
  have hneg : -(N : ℂ) ∈ leftHalfPlane := by
    change (-(N : ℂ)).re < 0
    simpa using neg_neg_of_pos hNpos
  have hone : (-1 : ℂ) ∈ leftHalfPlane := by
    change (-1 : ℂ).re < 0
    norm_num
  refine ⟨?_, ?_⟩
  · intro j hj
    have hj' : j ≤ C.k := Nat.le_of_lt_succ hj
    refine ⟨mul_le_mul_of_nonneg_left (hearlier j hj') (sq_nonneg _), ?_⟩
    let U : Set ℂ := {z | z.re < Real.log (δ / ‖(c : ℂ)‖)}
    let φ : ℂ → ℂ := fun ζ =>
      (C.h : ℂ) + (C.B : ℂ) * ζ + Complex.I * (C.w.im : ℂ)
    have hφ : MapsTo φ leftHalfPlane U := by
      intro ζ hζ
      change ζ.re < 0 at hζ
      change (φ ζ).re < _
      simp [φ, Complex.mul_re]
      exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hBpos hζ)).trans hH
    have hφDer : Differentiable ℂ φ := by
      dsimp [φ]
      fun_prop
    have hφInj : Injective φ := by
      intro z w he
      change (C.h : ℂ) + (C.B : ℂ) * z + Complex.I * (C.w.im : ℂ) =
        (C.h : ℂ) + (C.B : ℂ) * w + Complex.I * (C.w.im : ℂ) at he
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hBpos.ne')
        (add_left_cancel (add_right_cancel he))
    obtain ⟨hG, hz⟩ := hpieces j hj'
    let G := ((f c)^[j] ∘ g) ∘ φ
    have hG' : UnivalentOn leftHalfPlane G :=
      ⟨⟨leftHalfPlane_open, fun z hz' => (hG.1.2 _ (hφ hz')).comp z (hφDer z)⟩,
        fun z hz' w hw he => hφInj (hG.2 (hφ hz') (hφ hw) he)⟩
    have hz' : 0 ∉ G '' leftHalfPlane :=
      fun ⟨z, hzm, he⟩ => hz _ (hφ hzm) he
    have hbound := leftHalfPlane_norm_lower hN hG' hz'
    have hvalue {ζ : ℂ} (hζ : ζ ∈ leftHalfPlane) : G ζ = (f c)^[j] (C.P ζ) :=
      congrArg ((f c)^[j]) (hP ζ hζ).symm
    rwa [hvalue hone, hvalue hneg, C.mark] at hbound
  · obtain ⟨_, hstretch⟩ := HorizontalChart.stretch_lift C N hN
      (by rw [hS]; exact ENNReal.ofReal_lt_top)
    have hre := (horizontalStretch_coordinates C.h N C.w).1
    have hnorm : ‖(f c)^[C.k + 1] (C.P (-(N : ℂ)))‖ =
        Real.exp (-(κ : ℝ) - N * C.B) := by
      change ‖(Specs.YeChenExp.Exp.f c)^[C.k + 1] (C.P (-(N : ℂ)))‖ = _
      rw [iterate_succ_apply', hstretch]
      change ‖(c : ℂ) * Complex.exp (horizontalStretch C.h N C.w)‖ = _
      rw [norm_mul, Complex.norm_exp, hre, ← Real.exp_log (norm_pos_iff.mpr c.property),
        ← Real.exp_add]
      congr 1
      change _ = -(κ : ℝ) - N * (C.h - C.w.re)
      rw [hh]
      ring
    exact ⟨hnorm, hnorm.trans_lt (Real.exp_lt_exp.mpr (by nlinarith [mul_lt_mul_of_pos_left hB hNpos]))⟩

theorem nonreturn_reverse_lift :
    Specs.YeChenExp.NonreturnRecovery.nonreturn_reverse_lift_type := by
  intro c x y δ κ C D N hN hC hD hk he
  obtain ⟨hSC, hhC, hHC, hBC, _, _, g, hg, _, hPC⟩ := hC
  obtain ⟨hSD, hhD, _, _, _, _, q, hq, _, hPD⟩ := hD
  have hh : C.h = D.h := hhC.trans hhD.symm
  obtain ⟨_, hCeq⟩ := HorizontalChart.stretch_lift C N hN
    (by rw [hSC]; exact ENNReal.ofReal_lt_top)
  obtain ⟨_, hDeq⟩ := HorizontalChart.stretch_lift D N hN
    (by rw [hSD]; exact ENNReal.ofReal_lt_top)
  have ht : horizontalStretch C.h N C.w = horizontalStretch D.h N D.w := by
    change Specs.YeChenExp.MHorizontal.horizontalStretch C.h N C.w =
      Specs.YeChenExp.MHorizontal.horizontalStretch D.h N D.w
    rw [← hCeq, ← hDeq, hk, he]
  obtain ⟨hrC, hiC⟩ := horizontalStretch_coordinates C.h N C.w
  obtain ⟨hrD, hiD⟩ := horizontalStretch_coordinates D.h N D.w
  have hw : C.w = D.w := by
    apply Complex.ext
    · have h := congrArg Complex.re ht
      rw [hrC, hrD, ← hh] at h
      have hmul : N * (C.w.re - C.h) = N * (D.w.re - C.h) := add_left_cancel h
      linarith [mul_left_cancel₀ (zero_lt_one.trans hN).ne' hmul]
    · simpa only [hiC, hiD] using congrArg Complex.im ht
  have hdepth : C.B = D.B := by
    change C.h - C.w.re = D.h - D.w.re
    rw [hh, hw]
  let H := Real.log (δ / ‖(c : ℂ)‖)
  let U : Set ℂ := {z | z.re < H}
  let z := (C.h : ℂ) + (C.B : ℂ) * (-(N : ℂ)) + Complex.I * (C.w.im : ℂ)
  have hz : z ∈ U := by
    have hB : 0 < C.B := (Nat.cast_nonneg κ).trans_lt hBC
    change z.re < H
    have hre : z.re = C.h + C.B * (-N) := by simp [z, Complex.mul_re]
    rw [hre]
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hB (neg_neg_of_pos (zero_lt_one.trans hN)))).trans hHC
  have hneg : -(N : ℂ) ∈ leftHalfPlane := by
    change (-(N : ℂ)).re < 0
    simpa using neg_neg_of_pos (zero_lt_one.trans hN)
  rw [hPC _ hneg, hPD _ hneg, ← hh, ← hw, ← hdepth] at he
  have hcont {r : ℂ → ℂ} (hr : UnivalentOn U r) : ContinuousOn r U :=
    fun u hu => (hr.1.2 u hu).continuousAt.continuousWithinAt
  have hU : Convex ℝ U := convex_halfSpace_lt Complex.reLm.isLinear H
  have hproj : EqOn ((f c)^[C.k] ∘ g) ((f c)^[C.k] ∘ q) U := by
    intro u hu
    exact (hg.2.2.2 hu).trans (by rw [hk]; exact (hq.2.2.2 hu).symm)
  have hbranches := MarkedLog.iterate_lifts_eqOn c.property C.k hU.isPreconnected
    hz (hcont hg.2.2.1) (hcont hq.2.2.1) hproj he
  calc
    x = g C.w := hg.2.1.symm
    _ = q C.w := hbranches hg.1
    _ = y := hw.symm ▸ hq.2.1

theorem nonreturn_stretch_recovery :
    Specs.YeChenExp.NonreturnRecovery.nonreturn_stretch_recovery_type := by
  intro N hN
  have hNpos : 0 < N := zero_lt_one.trans hN
  have hdiff : 0 < N - 1 := sub_pos.mpr hN
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * Real.log N / (N - 1))
  refine ⟨K, ?_⟩
  intro κ hκ c δ E A hA
  have hκpos : (0 : ℝ) < κ :=
    (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hN.le)) hdiff.le).trans_lt
      (hK.trans_le (Nat.cast_le.mpr hκ))
  have hlarge := (div_lt_iff₀ hdiff).mp (hK.trans_le (Nat.cast_le.mpr hκ))
  have hcompare : Real.exp (-(N + 3) * (κ : ℝ) / 2) ≤
      N⁻¹ ^ 2 * Real.exp (-2 * (κ : ℝ)) := by
    rw [← exp_neg_two_log hNpos, ← Real.exp_add, Real.exp_le_exp]
    linarith [hlarge]
  have hlast : Real.exp (-(N + 1) * (κ : ℝ)) <
      Real.exp (-(N + 3) * (κ : ℝ) / 2) := by
    apply Real.exp_lt_exp.mpr
    linarith [mul_pos hdiff hκpos]
  have hfirst (x : E) : IsLeast
      {j : ℕ | ‖(f c)^[j] ((A x).P (-(N : ℂ)))‖ < Real.exp (-(N + 3) * (κ : ℝ) / 2)}
      ((A x).k + 1) := by
    obtain ⟨hearlier, _, hcross⟩ := nonreturn_stretch_estimates hN (hA x)
    refine ⟨hcross.trans hlast, ?_⟩
    intro j hj
    change ‖(f c)^[j] ((A x).P (-(N : ℂ)))‖ < _ at hj
    by_contra! hj'
    exact (not_lt_of_ge (hcompare.trans (((hearlier j hj').1).trans (hearlier j hj').2))) hj
  refine ⟨hfirst, ?_⟩
  intro x y he
  change (A x).P (-(N : ℂ)) = (A y).P (-(N : ℂ)) at he
  have hx := hfirst x
  rw [he] at hx
  have hk := Nat.succ.inj (hx.unique (hfirst y))
  exact Subtype.ext (nonreturn_reverse_lift hN (hA x) (hA y) hk he)

end YeChenExp
