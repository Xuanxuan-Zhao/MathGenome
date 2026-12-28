import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C05_01
import MathGenome.Internal.MultivariableAnalysis.D04.C09.GradientIntegral
import MathGenome.Internal.MultivariableAnalysis.D04.C09.Reparametrization

open Set D04 D04.C09 D04.C09.Reparametrization SingleVariableAnalysis.Riemann
open scoped ENNReal
open Specs.SingleVariableAnalysis.Ch08.Integral

namespace FourVolumeAnalysis.AN02

theorem pathLength :
  ∀ {n a b} {γ : IntervalPath n a b} (v : PiecewiseC1Data γ),
    ∃ h : ∀ i, realIntegrableValue (fun t => ‖v.velocity i t‖)
      (v.partition.point i.castSucc) (v.partition.point i.succ),
      length γ a b = ENNReal.ofReal (piecewiseSpeedIntegral v h) ∧ length γ a b < ∞ := by
  intro n a b γ v
  exact ⟨speed_integrable v, length_speed_integral v _⟩

theorem scalarIntegral :
  ∀ {n a b} {γ : IntervalPath n a b} (v : PiecewiseC1Data γ)
    (f : E n → ℝ), ContinuousOn f (trace γ) →
    ∃ hv : ScalarIntegrable v f, ∀ w : PiecewiseC1Data γ,
      ∃ hw : ScalarIntegrable w f, scalarLineIntegral v f hv = scalarLineIntegral w f hw := by
  intro n a b γ v f hf
  refine ⟨scalar_integrable v f hf, fun w => ⟨scalar_integrable w f hf, ?_⟩⟩
  exact scalarLineIntegral_independent v w f _ _

theorem fieldWork :
  ∀ {n a b} {γ : IntervalPath n a b} (v : PiecewiseC1Data γ)
    (F : E n → E n), ContinuousOn F (trace γ) →
    ∃ hv : WorkIntegrable v F, ∀ w : PiecewiseC1Data γ,
      ∃ hw : WorkIntegrable w F, workLineIntegral v F hv = workLineIntegral w F hw := by
  intro n a b γ v F hF
  refine ⟨work_integrable v F hF, fun w => ⟨work_integrable w F hF, ?_⟩⟩
  exact covectorLineIntegral_independent v w (workCovector F)
    (work_integrable v F hF) (work_integrable w F hF)

theorem changeParameter :
  ∀ {n a b c d} {γ : IntervalPath n a b} (v : PiecewiseC1Data γ)
    (h : ParameterChange a b c d) (f : E n → ℝ) (F : E n → E n),
    ContinuousOn f (trace γ) → ContinuousOn F (trace γ) →
    length (reparametrize γ h) c d = length γ a b ∧
    (StrictMonoOn h (Icc c d) ∨ StrictAntiOn h (Icc c d)) ∧
    ∃ w : PiecewiseC1Data (reparametrize γ h),
      ∃ sf : ScalarIntegrable v f, ∃ tf : ScalarIntegrable w f,
      ∃ sF : WorkIntegrable v F, ∃ tF : WorkIntegrable w F,
      scalarLineIntegral w f tf = scalarLineIntegral v f sf ∧
      (StrictMonoOn h (Icc c d) → workLineIntegral w F tF = workLineIntegral v F sF) ∧
      (StrictAntiOn h (Icc c d) → workLineIntegral w F tF = -workLineIntegral v F sF) := by
  intro n a b c d γ v h f F hf hF
  have hc : ContinuousOn (workCovector F) (trace γ) :=
    (innerSL ℝ (E := E n)).continuous.comp_continuousOn hF
  obtain ⟨w, sf, tf, sF, tF, hs, hi, hd⟩ :=
    continuous_reparametrize h v f (workCovector F) hf hc
  exact ⟨length_reparametrize γ h, monotonicity h, w, sf, tf, sF, tF, hs, hi, hd⟩

theorem workOfGradient :
  ∀ {n a b} {γ : IntervalPath n a b} (v : PiecewiseC1Data γ)
    (U : Set (E n)) (u : E n → ℝ) (F : E n → E n),
    IsOpen U → CrOn 1 U u → trace γ ⊆ U → EqOn F (scalarGradient u) (trace γ) →
    ∃ hw : WorkIntegrable v F, workLineIntegral v F hw = u (γ b) - u (γ a) := by
  intro n a b γ v U u F hU hu hγ he
  obtain ⟨_, hg, _, hval⟩ := gradient_integral v U u hU hu hγ
  have agree (i : Fin v.partition.n) :
      EqOn (fun t => inner ℝ (D04.scalarGradient u (γ t)) (v.velocity i t))
        (fun t => inner ℝ (F (γ t)) (v.velocity i t))
        (Icc (v.partition.point i.castSucc) (v.partition.point i.succ)) := by
    intro t ht
    have ht' : γ t ∈ trace γ := ⟨t, cell_subset_interval v.partition i ht, rfl⟩
    exact congrArg (fun x => inner ℝ x (v.velocity i t)) (he ht').symm
  choose hw hpiece using fun i => riemann_congr (hg i) (agree i)
  refine ⟨hw, Eq.trans ?_ hval⟩
  exact Finset.sum_congr (rfl : (Finset.univ : Finset (Fin v.partition.n)) = Finset.univ) (fun i _ => hpiece i)

end FourVolumeAnalysis.AN02
