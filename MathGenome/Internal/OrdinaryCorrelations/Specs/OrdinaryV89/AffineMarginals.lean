import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecords
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace OrdinaryV89.AffineMarginalsSpec

open AffineRecords

abbrev Marginal (k : ℕ) := unitInterval × ProfiniteInt × Phases k

def project {k : ℕ} (y : Record k) : Marginal k := (y.1, y.2.1, y.2.2.1)

noncomputable def compactTime (x : ℝ) : unitInterval :=
  compactify (Real.toNNReal x)

noncomputable def timeLaw (t : ℝ) : Measure unitInterval :=
  (ProbabilityTheory.cond (volume : Measure ℝ) (Ioc 0 t)).map compactTime

noncomputable def marginalLaw (k : ℕ) (t : ℝ) : Measure (Marginal k) :=
  (timeLaw t).prod (ProfiniteInt.haar.prod (phaseLaw k))

def convergenceStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (t : ℝ), 0 < t →
    ∀ f : Marginal k →ᵇ ℝ,
      Tendsto (fun N : ℝ => ∫ x, f x ∂((finiteLaw v N t).map project)) atTop
        (𝓝 (∫ x, f x ∂marginalLaw k t))

def timeAtomlessStatement : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ x : unitInterval, timeLaw t {x} = 0

end OrdinaryV89.AffineMarginalsSpec
