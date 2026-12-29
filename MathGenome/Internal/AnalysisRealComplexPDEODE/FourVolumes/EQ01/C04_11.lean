import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C04_11
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C04_06
import MathGenome.Internal.LinearPDE.P201.Heat.LpSmoothing
import MathGenome.Internal.LinearPDE.P201.Heat.DistributionRegularity
import MathGenome.Internal.LinearPDE.P201.Common.SobolevScalars

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory
open scoped ContDiff
namespace FourVolumes.EQ01.C04_11
open P201Specs

theorem smoothing : Spec.smoothing := P201.Heat.lpSmoothing
theorem recovery : Spec.recovery := ⟨C04_06.semigroup, C04_06.recovery⟩
theorem realRegularity : Spec.realRegularity := P201.Heat.distributionRegularity

variable {d : ℕ} {Ω : Domain d}

private def liftTest : Test ℝ Ω →L[ℝ] Test ℂ Ω :=
  TestFunction.postcompCLM Complex.ofRealCLM

private def component (L : ℂ →L[ℝ] ℝ) (u : Distribution ℂ Ω) : Distribution ℝ Ω :=
  L.comp ((u.restrictScalars ℝ).comp liftTest)

private lemma component_regular (L : ℂ →L[ℝ] ℝ) {f : Space d → ℂ}
    (hf : ContDiffOn ℝ ∞ f Ω) :
    component L (regularDistribution Ω f) = regularDistribution Ω (L ∘ f) := by
  have hi := hf.continuousOn.locallyIntegrableOn (μ := volume) Ω.isOpen.measurableSet
  have hj := (L.continuous.comp_continuousOn hf.continuousOn).locallyIntegrableOn
    (μ := volume) Ω.isOpen.measurableSet
  ext φ
  change L (regularDistribution Ω f (liftTest φ)) = regularDistribution Ω (L ∘ f) φ
  simp only [regularDistribution, P102.U4.regularDistribution,
    TestFunction.integralAgainstBilinCLM_eq_integral hi,
    TestFunction.integralAgainstBilinCLM_eq_integral hj]
  rw [← L.integral_comp_comm ((liftTest φ).integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hi)]
  apply integral_congr_ae
  filter_upwards [] with x
  change L ((φ x : ℂ) * f x) = φ x * L (f x)
  rw [← Complex.real_smul, map_smul, smul_eq_mul]

private lemma component_ext {u v : Distribution ℂ Ω}
    (hr : component Complex.reCLM u = component Complex.reCLM v)
    (hi : component Complex.imCLM u = component Complex.imCLM v) : u = v := by
  have he (φ : Test ℝ Ω) : u (liftTest φ) = v (liftTest φ) :=
    Complex.ext (congrArg (fun w : Distribution ℝ Ω => w φ) hr)
      (congrArg (fun w : Distribution ℝ Ω => w φ) hi)
  apply ContinuousLinearMap.ext
  intro ψ
  let r := TestFunction.postcompCLM Complex.reCLM ψ
  let i := TestFunction.postcompCLM Complex.imCLM ψ
  have hψ : ψ = liftTest r + Complex.I • liftTest i := by
    apply TestFunction.ext
    intro x
    change ψ x = ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  rw [hψ, map_add, map_add, map_smul, map_smul, he, he]

theorem complexRegularity : Spec.complexRegularity := by
  intro n hn Ω u hu
  have heat (L : ℂ →L[ℝ] ℝ) : Heat.distributionHeat (component L u) = 0 := by
    ext φ
    rw [P201.Heat.distributionHeat_pairing]
    change L (u (liftTest (P201.Heat.heatAdjointTest φ))) = 0
    have h := congrArg (fun w : Distribution ℂ Ω => w (liftTest φ)) hu
    have hz : u (liftTest (P201.Heat.heatAdjointTest φ)) = 0 := by
      simpa [liftTest, P201.Heat.heatAdjointTest, distributionDerivative,
        P102.U4.distributionPartial, Multiset.insert_eq_cons, Multiset.sort_cons,
        Multiset.sort_singleton, P201.SobolevScalars.testPartial_postcomp] using h
    rw [hz, map_zero]
  obtain ⟨r,hr,er,_⟩ := realRegularity n hn Ω _ (heat Complex.reCLM)
  obtain ⟨i,hi,ei,_⟩ := realRegularity n hn Ω _ (heat Complex.imCLM)
  let f : Space (n+1) → ℂ := fun x => (r x : ℂ) + (i x : ℂ) * Complex.I
  have hf : ContDiffOn ℝ ∞ f Ω :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hr).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hi).mul contDiffOn_const)
  refine ⟨f, hf, component_ext ?_ ?_⟩
  · rw [component_regular _ hf, show Complex.reCLM ∘ f = r by ext x; simp [f], er]
  · rw [component_regular _ hf, show Complex.imCLM ∘ f = i by ext x; simp [f], ei]

end FourVolumes.EQ01.C04_11
