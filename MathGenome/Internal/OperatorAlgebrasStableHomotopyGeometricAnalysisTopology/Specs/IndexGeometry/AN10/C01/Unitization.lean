import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Banach
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.BanachAlgebra.UnitizationQuotient
import Mathlib.Analysis.Analytic.Basic

namespace Specs.IndexGeometry.AN10.C01
open Specs.IndexGeometry.AN10.Banach
universe u

/-- The pair coordinates in the library are (algebra element, complex scalar)
on the same WithLp 1 unitization as forcedUnitization. -/
def unitization : Prop :=
  Specs.ExpandedFA.BanachAlgebra.UnitizationQuotient.UnitizationFormulas.{u} ∧
  ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A],
    IsBanach A → IsUnitalBanach (forcedUnitization A)

def neumannSeries : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A], IsUnitalBanach A →
    ∀ c : A, ‖c‖ < 1 →
      IsUnit (1 - c) ∧ HasSum (fun n : ℕ => c ^ n) (Ring.inverse (1 - c))

def inversion : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A], IsUnitalBanach A →
    IsOpen {x : A | IsUnit x} ∧ ContinuousOn Ring.inverse {x : A | IsUnit x}

def resolventIdentity : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A], IsUnitalBanach A →
    ∀ (a : A) (z w : ℂ), z ∉ Banach.spectrum A a → w ∉ Banach.spectrum A a →
      Banach.resolvent A a z - Banach.resolvent A a w =
        (w - z) • (Banach.resolvent A a z * Banach.resolvent A a w)

def resolventAnalytic : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A], IsUnitalBanach A →
    ∀ a : A, AnalyticOnNhd ℂ (Banach.resolvent A a) (Banach.spectrum A a)ᶜ

def resolventBound : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A], IsUnitalBanach A →
    ∀ (a : A) (z : ℂ), ‖a‖ < ‖z‖ →
      z ∉ Banach.spectrum A a ∧ ‖Banach.resolvent A a z‖ ≤ (‖z‖ - ‖a‖)⁻¹

end Specs.IndexGeometry.AN10.C01
