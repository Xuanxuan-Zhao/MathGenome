import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.PeriodicDistributions

open ExpandedFA.PartIV.Periodic

namespace JointAnalysis.AN07.D04_04Spec

def smoothTopology : Prop := ∀ a : ℕ,
  ExpandedFA.P1.FrechetSpace ℂ (Smooth ℂ a) ∧
  Monotone (smoothPartialSeminorm ℂ a) ∧ WithSeminorms (smoothPartialSeminorm ℂ a)

def fourierExpansion : Prop := ∀ (a : ℕ) (h : Smooth ℂ a),
  (∀ n, testFourierCoeff h n = UnitAddTorus.mFourierCoeff h.val n) ∧
  HasSum (fun n => testFourierCoeff h n • character n) h

def torusDual : Prop := ∀ (a : ℕ) (c : Lattice a → ℂ), PolynomialGrowth c →
  ∃ u : TorusDistribution ℂ a,
    (∀ n, u (character (-n)) = c n) ∧
    (∀ v : TorusDistribution ℂ a, (∀ n, v (character (-n)) = c n) → v = u) ∧
    ∀ h : Smooth ℂ a,
      Summable (fun n => ‖c n * testFourierCoeff h (-n)‖) ∧
      HasSum (fun n => c n * testFourierCoeff h (-n)) (u h)

end JointAnalysis.AN07.D04_04Spec
