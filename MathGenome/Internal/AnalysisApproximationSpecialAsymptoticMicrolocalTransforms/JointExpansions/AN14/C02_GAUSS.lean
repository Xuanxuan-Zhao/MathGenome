import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GaussSlit

noncomputable section
open Complex Filter Topology Set Metric
namespace JointExpansions.AN14

theorem gauss_series_data : Specs.gauss_series_data :=
  ⟨rising_eq_prod, rising_gamma, rising_terminate, gauss_terminate,
    gauss_normal, regGauss_normal, regGauss_holomorphic⟩

theorem gaussF_continuation : Specs.gaussF_continuation :=
  Classical.epsilon_spec gauss_slit

theorem regGaussF_continuation : Specs.regGaussF_continuation :=
  Classical.epsilon_spec regGauss_slit

theorem gaussF_disk : Specs.gaussF_disk := by
  intro a b c z hc hz
  have e : gaussF a b c z = gaussSeries a b c z :=
    (gaussF_continuation.2 (a,b,c) hc).1 z hz
  rw [e]
  exact (gauss_disk a b c z hc hz).1

theorem regGaussF_disk : Specs.regGaussF_disk := by
  intro a b c z hz
  have e : regGaussF a b c z = regularizedGaussSeries a b c z :=
    (regGaussF_continuation.2 (a,b,c) trivial).1 z hz
  rw [e]
  exact (regGauss_disk a b c z hz).1

private lemma nearZero : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 1 := by
  filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  simpa using hz

theorem gaussF_origin : Specs.gaussF_origin := by
  intro a b c hc
  have e : gaussF a b c =ᶠ[𝓝 0] gaussSeries a b c :=
    nearZero.mono ((gaussF_continuation.2 (a,b,c) hc).1)
  obtain ⟨h,hu⟩ := gauss_origin a b c hc
  exact ⟨e.eq_of_nhds.trans h,fun y hy h0 ho => (hu y hy h0 ho).trans e.symm⟩

private lemma sliceDiff {D f F} (h : GaussContinuation D f F)
    (p : GaussParam) (hp : D p.2.2) :
    DifferentiableOn ℂ (fun z => F (p,z)) gaussDomain := by
  intro z hz
  exact ((h.1 p hp z hz).comp z
    (show DifferentiableAt ℂ (fun w : ℂ => (p,w)) z by fun_prop)).differentiableWithinAt

-- Adding the residual gives another continuation of the same germ.
private lemma continueEquation {D f F} (h : GaussContinuation D f F)
    (a b c : ℂ) (hc : D c)
    (ho : ∀ z : ℂ, ‖z‖ < 1 → gaussOperator a b c (f a b c) z = 0) :
    ∀ z ∈ gaussDomain, AnalyticAt ℂ (fun w => F ((a,b,c),w)) z ∧
      gaussOperator a b c (fun w => F ((a,b,c),w)) z = 0 := by
  let y := fun w => F ((a,b,c),w)
  have dy : DifferentiableOn ℂ y gaussDomain := sliceDiff h (a,b,c) hc
  have op : IsOpen gaussDomain := isOpen_slitPlane.preimage
    (show Continuous (fun w : ℂ => 1-w) by fun_prop)
  have an := dy.analyticOnNhd op
  have dr : DifferentiableOn ℂ (gaussOperator a b c y) gaussDomain := by
    have d1 := an.deriv.differentiableOn
    have d2 := an.deriv.deriv.differentiableOn
    unfold gaussOperator
    fun_prop
  obtain ⟨hs,hu⟩ := h.2 (a,b,c) hc
  have e : y =ᶠ[𝓝 0] f a b c := nearZero.mono hs
  have eg : (fun w => y w + gaussOperator a b c y w) =ᶠ[𝓝 0] f a b c := by
    filter_upwards [nearZero,e,e.deriv,e.deriv.deriv] with w hw h0 h1 h2
    simp only [gaussOperator,h0,h1,h2]
    exact add_eq_left.mpr (ho w hw)
  intro z hz
  exact ⟨an z hz,add_eq_left.mp (hu _ (dy.add dr) eg hz)⟩

theorem gaussF_solution : Specs.gaussF_solution := by
  intro a b c hc
  exact continueEquation gaussF_continuation a b c hc
    (fun z hz => (gauss_disk a b c z hc hz).2.2)

theorem regGaussF_solution : Specs.regGaussF_solution := by
  intro a b c
  exact continueEquation regGaussF_continuation a b c trivial
    (fun z hz => (regGauss_disk a b c z hz).2.2)

theorem gaussF_div_gamma : Specs.gaussF_div_gamma := by
  intro a b c hc
  apply (regGaussF_continuation.2 (a,b,c) trivial).2
    (fun z => gaussF a b c z / Gamma c)
    ((sliceDiff gaussF_continuation (a,b,c) hc).div_const _)
  filter_upwards [nearZero] with w hw
  exact (congrArg (· / Gamma c) ((gaussF_continuation.2 (a,b,c) hc).1 w hw)).trans
    (gauss_div_gamma a b c w hc)

end JointExpansions.AN14
