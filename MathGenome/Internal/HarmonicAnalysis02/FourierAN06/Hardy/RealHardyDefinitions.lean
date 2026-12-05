import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.RealHardyDefinitions
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeGeometry
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Module

/-! Real Hardy space data and the basic facts about the grand maximal function. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace FourierAN06.Hardy.RealHardyDefinitions

open ExpandedFA.PartIV

abbrev Euclidean := Specs.FourierAN06.Hardy.RealHardyDefinitions.Euclidean
abbrev Schwartz := Specs.FourierAN06.Hardy.RealHardyDefinitions.Schwartz
abbrev Tempered := Specs.FourierAN06.Hardy.RealHardyDefinitions.Tempered
abbrev Scale := Specs.FourierAN06.Hardy.RealHardyDefinitions.Scale
abbrev pairing := @Specs.FourierAN06.Hardy.RealHardyDefinitions.pairing
abbrev convolve := @Specs.FourierAN06.Hardy.RealHardyDefinitions.convolve
abbrev cancellationOrder := Specs.FourierAN06.Hardy.RealHardyDefinitions.cancellationOrder
abbrev Admissible := Specs.FourierAN06.Hardy.RealHardyDefinitions.Admissible
abbrev GrandTest := Specs.FourierAN06.Hardy.RealHardyDefinitions.GrandTest
abbrev grandMaximal := @Specs.FourierAN06.Hardy.RealHardyDefinitions.grandMaximal
abbrev hardyENorm := @Specs.FourierAN06.Hardy.RealHardyDefinitions.hardyENorm
abbrev IsHardy := @Specs.FourierAN06.Hardy.RealHardyDefinitions.IsHardy
abbrev monomial := @Specs.FourierAN06.Hardy.RealHardyDefinitions.monomial
abbrev HasVanishingMoments := @Specs.FourierAN06.Hardy.RealHardyDefinitions.HasVanishingMoments
abbrev IsAtom := @Specs.FourierAN06.Hardy.RealHardyDefinitions.IsAtom
abbrev ofIntegrable := @Specs.FourierAN06.Hardy.RealHardyDefinitions.ofIntegrable
abbrev DistributionalSum := @Specs.FourierAN06.Hardy.RealHardyDefinitions.DistributionalSum
abbrev coefficientPSum := Specs.FourierAN06.Hardy.RealHardyDefinitions.coefficientPSum
abbrev IsAtomicExpansion := @Specs.FourierAN06.Hardy.RealHardyDefinitions.IsAtomicExpansion
abbrev atomicENorm := @Specs.FourierAN06.Hardy.RealHardyDefinitions.atomicENorm

@[simp]
theorem kernelTest_apply {d : ℕ} (φ : Schwartz d) (t : Scale) (x z : Euclidean d) :
    HardyFixedMaximalSpec.kernelTest φ t x z = (t.val ^ d)⁻¹ • φ (t.val⁻¹ • (x - z)) := by
  simp only [HardyFixedMaximalSpec.kernelTest, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.compSubConstCLM_apply, ContinuousLinearEquiv.smulLeft_apply_apply,
    Units.smul_def, Units.val_mk0]
  congr 2
  module

theorem grandTest_representable {d N : ℕ} {θ : Euclidean d → ℂ}
    (hθ : HardyMaximalSpec.IsTest N θ) :
    ∃ v : GrandTest d N, (v.val : Euclidean d → ℂ) = θ := by
  have hcompact : HasCompactSupport θ :=
    (isCompact_closedBall (0 : Euclidean d) 1).of_isClosed_subset (isClosed_tsupport θ)
      (hθ.2.1.trans Metric.ball_subset_closedBall)
  exact ⟨⟨hcompact.toSchwartzMap hθ.1, hθ⟩, rfl⟩

theorem grandMaximal_superlevel {d : ℕ} (N : ℕ) (f : Tempered d) (s : ℝ≥0∞) :
    {x | s < grandMaximal N f x} =
      ⋃ (θ : GrandTest d N) (t : Scale) (y : Euclidean d)
        (_ : s < ‖convolve θ.val f t y‖ₑ), Metric.ball y t.val := by
  ext x
  simp only [Specs.FourierAN06.Hardy.RealHardyDefinitions.grandMaximal, Set.mem_ofPred_eq,
    Set.mem_iUnion, Metric.mem_ball, lt_iSup_iff]
  constructor
  · rintro ⟨θ, t, y, hdist, hs⟩
    exact ⟨θ, t, y, hs, hdist⟩
  · rintro ⟨θ, t, y, hs, hdist⟩
    exact ⟨θ, t, y, hdist, hs⟩

theorem grandMaximal_lowerSemicontinuous {d : ℕ} (N : ℕ) (f : Tempered d) :
    LowerSemicontinuous (grandMaximal N f) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro s
  change IsOpen {x | s < grandMaximal N f x}
  rw [grandMaximal_superlevel]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => Metric.isOpen_ball

theorem grandMaximal_measurable {d : ℕ} (N : ℕ) (f : Tempered d) :
    Measurable (grandMaximal N f) :=
  (grandMaximal_lowerSemicontinuous N f).measurable

@[simp]
theorem ofIntegrable_apply {d : ℕ} {a : Euclidean d → ℂ}
    (ha : Integrable a volume) (v : Schwartz d) :
    ofIntegrable a ha v = ∫ x, v x * a x ∂volume := by
  let : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  change MeasureTheory.Lp.toTemperedDistribution (p := 1) (μ := volume) (ha.toL1 a) v = _
  rw [MeasureTheory.Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toL1] with x hx
  rw [hx, smul_eq_mul]

variable {d : ℕ} {p : ℝ} {r : ℝ≥0∞} {m : ℕ} {I : AN06.Geometry.Cube d}
  {a : Euclidean d → ℂ}

private theorem integrableOn_atom (h : IsAtom p r m I a) :
    IntegrableOn a (AN06.Geometry.cubeSet I) volume := by
  have hr : 1 ≤ r := by
    rcases h.1 with rfl | rfl
    · exact one_le_two
    · exact le_top
  exact (h.2.2.1.locallyIntegrable hr).integrableOn_isCompact (AN06.Geometry.isCompact_cubeSet I)

theorem IsAtom.integrable (h : IsAtom p r m I a) : Integrable a volume := by
  exact (integrableOn_atom h).integrable_of_ae_notMem_eq_zero h.2.1

theorem IsAtom.moment_integrable (h : IsAtom p r m I a) (α : Fin d → ℕ) :
    Integrable (fun x => monomial α x * a x) volume := by
  have hmonomial : Continuous (monomial α : Euclidean d → ℂ) := by
    change Continuous (fun x : Euclidean d => ∏ i, (x i : ℂ) ^ α i)
    fun_prop
  have hOn := (integrableOn_atom h).continuousOn_mul hmonomial.continuousOn
    (AN06.Geometry.isCompact_cubeSet I)
  apply hOn.integrable_of_ae_notMem_eq_zero
  filter_upwards [h.2.1] with x hx hI
  rw [hx hI, mul_zero]

theorem distributionalSum_iff {d : ℕ} (c : ℕ → ℂ) (a : ℕ → Euclidean d → ℂ)
    (ha : ∀ j, Integrable (a j) volume) (f : Tempered d) :
    DistributionalSum c a f ↔
      Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, c j • ofIntegrable (a j) (ha j))
        atTop (𝓝 f) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  simp [Specs.FourierAN06.Hardy.RealHardyDefinitions.DistributionalSum, ofIntegrable_apply, smul_eq_mul]

end FourierAN06.Hardy.RealHardyDefinitions
