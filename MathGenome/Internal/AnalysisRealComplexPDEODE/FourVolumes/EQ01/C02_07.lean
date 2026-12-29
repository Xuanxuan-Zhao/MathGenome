import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Evolution
import MathGenome.Internal.LinearPDE.P201.Common.Duhamel
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
open Set MeasureTheory ExpandedFA ExpandedFA.Semigroups Filter Topology
open scoped NNReal
namespace FourVolumes.EQ01.C02_07
open Evolution Expected

theorem mild : Expected.Mild := by
  intro 𝕜 X _ _ _ _ S b hb x f hf
  obtain ⟨hint, hzero, hsol, _⟩ := P201.Common.Duhamel.integrated_duhamel S b hb x f hf
  exact ⟨hint, hsol.1, hzero⟩

theorem classical_formula : Expected.Classical := by
  intro 𝕜 X _ _ _ _ S b hb x f u hf hu
  exact (P201.Common.Duhamel.classical_converse S b hb x f
    (hf.integrableOn_Icc) u hu).2.2

private def flow : C0Semigroup ℝ Space where
  operators := fun _ => ContinuousLinearMap.id ℝ Space
  at_zero := rfl
  add_time := fun _ _ => rfl
  strong_zero := fun _ => tendsto_const_nhds

private theorem zeroLimit (x : Space) : C0SemigroupSpec.hasGeneratorLimitValue flow x 0 := by
  simp [C0SemigroupSpec.hasGeneratorLimitValue, C0SemigroupSpec.differenceQuotientValue, flow]

private theorem inDomain (x : Space) : x ∈ (Generator flow).domain :=
  ⟨0, zeroLimit x⟩

private theorem constantClassical (x : Space) (b : ℝ≥0) :
    IsClassicalSolution flow b x (fun _ => 0) (fun _ => x) := by
  have hz : Generator flow ⟨x, inDomain x⟩ = 0 :=
    tendsto_nhds_unique (inDomain x).choose_spec (zeroLimit x)
  refine ⟨rfl, fun _ => inDomain x, contDiffOn_const, ?_, continuous_const⟩
  intro t
  change HasDerivWithinAt (fun _ : ℝ => x) (Generator flow ⟨x, inDomain x⟩ + 0) _ _
  rw [hz, add_zero]
  exact (hasDerivAt_const _ x).hasDerivWithinAt

private theorem onClosedInterval {g : ℝ → ℝ} (hg : Continuous g)
    (he : g =ᵐ[volume] (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)))
    {a b c : ℝ} (hab : a < b)
    (hc : ∀ z ∈ Ioo a b, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) z = c) :
    EqOn g (fun _ => c) (Icc a b) := by
  rw [← closure_Ioo hab.ne]
  apply EqOn.closure _ hg continuous_const
  apply Measure.eqOn_Ioo_of_ae_eq (μ := volume) _ hg.continuousOn continuousOn_const
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_Ioo] with z hz hmem
  exact hz.trans (hc z hmem)

theorem spatial_example : Expected.SpatialExample := by
  let x : Space := indicatorConstLp 2 (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    (by simp [Real.volume_Ioo]) (1 : ℝ)
  have hx : ⇑x =ᵐ[volume] (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  refine ⟨flow, x, fun _ => rfl, hx, fun b _ => constantClassical x b,
    contDiff_const, ⟨⟨x, inDomain x⟩, rfl, contDiff_const⟩, ?_⟩
  rintro ⟨g, hg, he⟩
  have right : g 0 = 1 :=
    onClosedInterval hg (he.trans hx) zero_lt_one
      (fun _ hz => indicator_of_mem hz _) (left_mem_Icc.mpr zero_le_one)
  have left : g 0 = 0 :=
    onClosedInterval hg (he.trans hx) (neg_lt_zero.mpr zero_lt_one)
      (fun _ hz => indicator_of_notMem (fun h => hz.2.not_ge h.1.le) _)
      (right_mem_Icc.mpr (neg_nonpos.mpr zero_le_one))
  exact zero_ne_one (left.symm.trans right)

end FourVolumes.EQ01.C02_07
