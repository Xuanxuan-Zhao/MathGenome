import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MFourierTests
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPeriodicApprox
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Data.Int.Interval

noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped ContDiff

namespace Geo05

private abbrev Frequency := Fin 2 → ℤ
private abbrev ComplexL2 := Lp ℂ 2 haar

private def frequencyBox (n : ℕ) : Finset Frequency :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) (n : ℤ)

private theorem frequencyBox_tendsto : Tendsto frequencyBox atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro n m hnm
    have h : (n : ℤ) ≤ (m : ℤ) := by exact_mod_cast hnm
    exact Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc (neg_le_neg h) h
  · intro k
    refine ⟨max (k 0).natAbs (k 1).natAbs, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi : (k i).natAbs ≤ max (k 0).natAbs (k 1).natAbs := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    simp only [Finset.mem_Icc]
    omega

private def realFourierSum (s : Finset Frequency) (c : Frequency → ℂ) (x : T) : ℝ :=
  ∑ k ∈ s, (c k * mFourier k x).re

private def realFourierSumLp (s : Finset Frequency) (c : Frequency → ℂ) : TorusL2 :=
  Complex.reCLM.compLp (∑ k ∈ s, c k • mFourierLp 2 k : ComplexL2)

private theorem coe_realFourierSumLp (s : Finset Frequency) (c : Frequency → ℂ) :
    realFourierSumLp s c =ᵐ[haar] realFourierSum s c := by
  have hterm (k : Frequency) :
      (⇑(c k • mFourierLp 2 k : ComplexL2)) =ᵐ[haar] fun x => c k * mFourier k x := by
    filter_upwards [Lp.coeFn_smul (c k) (mFourierLp 2 k), coeFn_mFourierLp 2 k] with x hx hy
    change (c k • mFourierLp 2 k : ComplexL2) x = c k * (mFourierLp 2 k : ComplexL2) x at hx
    change (mFourierLp 2 k : ComplexL2) x = mFourier k x at hy
    exact hx.trans (congrArg (c k * ·) hy)
  have hsum :
      (⇑(∑ k ∈ s, c k • mFourierLp 2 k : ComplexL2)) =ᵐ[haar]
        fun x => ∑ k ∈ s, c k * mFourier k x := by
    filter_upwards [Lp.coeFn_fun_finsetSum s (fun k => (c k • mFourierLp 2 k :
      ComplexL2)), ae_all_iff.mpr hterm] with x hx hterms
    exact hx.trans (Finset.sum_congr rfl fun k _ => hterms k)
  filter_upwards [Complex.reCLM.coeFn_compLp'
      (∑ k ∈ s, c k • mFourierLp 2 k : ComplexL2), hsum] with x hx hy
  simp only [realFourierSumLp, hx, hy, realFourierSum, Complex.reCLM_apply, Complex.re_sum]

private theorem tendsto_realFourierSumLp (w : ComplexL2) :
    Tendsto (fun n => realFourierSumLp (frequencyBox n) (mFourierCoeff (⇑w))) atTop
      (nhds (Complex.reCLM.compLp w)) := by
  have h : Tendsto (fun s : Finset Frequency => ∑ k ∈ s, mFourierCoeff (⇑w) k • mFourierLp 2 k)
      atTop (nhds w) := hasSum_mFourier_series_L2 w
  exact ((Complex.reCLM.compLpL 2 haar).continuous.tendsto w).comp (h.comp frequencyBox_tendsto)

private def derivativeMultiplier (i : Fin 2) (k : Frequency) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)

open private fourierPhase mFourier_proj from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MFourierTests

private theorem smooth_realFourierSum (s : Finset Frequency) (c : Frequency → ℂ) :
    IsSmoothPeriodic (realFourierSum s c) := by
  change ContDiff ℝ ∞ (fun y : E => ∑ k ∈ s, (c k * mFourier k (proj y)).re)
  simp_rw [mFourier_proj]
  exact ContDiff.sum fun k _ =>
    Complex.reCLM.contDiff.comp (contDiff_const.mul (fourierPhase k).contDiff.cexp)

private theorem periodicPartial_realFourierSum (s : Finset Frequency) (c : Frequency → ℂ)
    (i : Fin 2) :
    periodicPartial (realFourierSum s c) i =
      realFourierSum s (fun k => derivativeMultiplier i k * c k) := by
  funext x
  let y := torusRepresentative x
  have hterm (k : Frequency) :
      HasFDerivAt (fun z : E => (c k * mFourier k (proj z)).re)
        (Complex.reCLM.comp ((c k * mFourier k x) • fourierPhase k)) y := by
    have he : Complex.exp (fourierPhase k y) = mFourier k x := by
      rw [← mFourier_proj, proj_torusRepresentative]
    simp_rw [mFourier_proj]
    have hd := ((fourierPhase k).hasFDerivAt.cexp (x := y)).const_mul (c k)
    rw [he, smul_smul] at hd
    exact Complex.reCLM.hasFDerivAt.comp y hd
  have hphase (k : Frequency) : fourierPhase k (Pi.single i 1) = derivativeMultiplier i k := by
    simp only [fourierPhase, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp [derivativeMultiplier]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  change fderiv ℝ (fun z : E => ∑ k ∈ s, (c k * mFourier k (proj z)).re) y
      (Pi.single i 1) = _
  rw [(HasFDerivAt.fun_sum fun k (_ : k ∈ s) => hterm k).fderiv]
  simp only [realFourierSum, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, hphase, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => congrArg Complex.re (by ring)

private def realCoordinate (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

private def coordinateInclusion (i : Fin 2) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℝ) i)

private def assembleCoordinates (v : Fin 2 → TorusL2) : TorusVectorL2 :=
  ∑ i, (coordinateInclusion i).compLp (v i)

private theorem coe_assembleCoordinates (v : Fin 2 → TorusL2) (i : Fin 2) :
    (fun x => WithLp.ofLp (assembleCoordinates v x) i) =ᵐ[haar] v i := by
  have hs := Lp.coeFn_fun_finsetSum Finset.univ (fun j => (coordinateInclusion j).compLp (v j))
  have hc := ae_all_iff.mpr (fun j => (coordinateInclusion j).coeFn_compLp' (v j))
  filter_upwards [hs, hc] with x hx hy
  change WithLp.ofLp (assembleCoordinates v x) i = v i x
  rw [assembleCoordinates, hx]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, hy]
  change (∑ j : Fin 2, Pi.single j (v j x) i) = v i x
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

private theorem coeff_congr {u v : T → ℂ} (huv : u =ᵐ[haar] v) (k : Frequency) :
    mFourierCoeff u k = mFourierCoeff v k := by
  apply integral_congr_ae
  filter_upwards [huv] with x hx
  rw [hx]

/-- Smooth periodic approximants with joint strong convergence of the function and gradient. -/
theorem exists_smooth_periodic_approximation (f : TorusL2) (G : TorusVectorL2)
    (h : HasDistributionalGradient f G) :
    ∃ (φ : ℕ → T → ℝ) (u : ℕ → TorusL2) (V : ℕ → TorusVectorL2),
      (∀ n, IsSmoothPeriodic (φ n)) ∧
      (∀ n, u n =ᵐ[haar] φ n) ∧
      (∀ n i, (fun x => WithLp.ofLp (V n x) i) =ᵐ[haar] periodicPartial (φ n) i) ∧
      Tendsto u atTop (nhds f) ∧ Tendsto V atTop (nhds G) := by
  let fc : ComplexL2 := Complex.ofRealCLM.compLp f
  let gc (i : Fin 2) : ComplexL2 := (Complex.ofRealCLM.comp (realCoordinate i)).compLp G
  have hfc : fc =ᵐ[haar] fun x => (f x : ℂ) := Complex.ofRealCLM.coeFn_compLp' f
  have hgc (i : Fin 2) : gc i =ᵐ[haar] fun x => (WithLp.ofLp (G x) i : ℂ) :=
    (Complex.ofRealCLM.comp (realCoordinate i)).coeFn_compLp' G
  have hc (i : Fin 2) (k : Frequency) :
      mFourierCoeff (⇑(gc i)) k = derivativeMultiplier i k * mFourierCoeff (⇑fc) k := by
    rw [coeff_congr (hgc i) k, coeff_congr hfc k]
    exact mFourierCoeff_distributionalGradient f G h k i
  have hfr : Complex.reCLM.compLp fc = f := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp' fc, hfc] with x hx hy
    simp [hx, hy]
  have hgr (i : Fin 2) : Complex.reCLM.compLp (gc i) = (realCoordinate i).compLp G := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp' (gc i), hgc i,
      (realCoordinate i).coeFn_compLp' G] with x hx hy hz
    rw [hx, hy, hz]
    rfl
  let u (n : ℕ) := realFourierSumLp (frequencyBox n) (mFourierCoeff (⇑fc))
  let v (n : ℕ) (i : Fin 2) := realFourierSumLp (frequencyBox n) (mFourierCoeff (⇑(gc i)))
  let φ (n : ℕ) := realFourierSum (frequencyBox n) (mFourierCoeff (⇑fc))
  refine ⟨φ, u, fun n => assembleCoordinates (v n), fun n => smooth_realFourierSum _ _,
    fun n => coe_realFourierSumLp _ _, ?_, ?_, ?_⟩
  · intro n i
    apply (coe_assembleCoordinates (v n) i).trans
    change realFourierSumLp (frequencyBox n) (mFourierCoeff (⇑(gc i))) =ᵐ[haar]
      periodicPartial (realFourierSum (frequencyBox n) (mFourierCoeff (⇑fc))) i
    rw [periodicPartial_realFourierSum]
    have hcoeff := funext (hc i)
    rw [← hcoeff]
    exact coe_realFourierSumLp _ _
  · rw [← hfr]
    exact tendsto_realFourierSumLp fc
  · have hv (i : Fin 2) :
        Tendsto (fun n => v n i) atTop (nhds ((realCoordinate i).compLp G)) := by
      rw [← hgr]
      exact tendsto_realFourierSumLp (gc i)
    have hlim : assembleCoordinates (fun i => (realCoordinate i).compLp G) = G := by
      apply Lp.ext
      have hi (i : Fin 2) :
          (fun x => WithLp.ofLp (assembleCoordinates (fun j => (realCoordinate j).compLp G) x) i)
            =ᵐ[haar] (fun x => WithLp.ofLp (G x) i) :=
        (coe_assembleCoordinates _ i).trans ((realCoordinate i).coeFn_compLp' G)
      filter_upwards [ae_all_iff.mpr hi] with x hx
      exact WithLp.ofLp_injective 2 (funext hx)
    rw [← hlim]
    apply tendsto_finsetSum
    intro i _
    exact ((coordinateInclusion i).compLpL 2 haar).continuous.continuousAt.tendsto.comp (hv i)

end Geo05
