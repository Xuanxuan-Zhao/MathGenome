import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Banach
import Mathlib.Analysis.Normed.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace Specs.IndexGeometry.AN10.C01.DualNumbers

open Banach TrivSqZeroExt
open scoped DualNumber

/-- Coordinates in the basis 1, ε. -/
def element (a b : ℂ) : DualNumber ℂ := (a, b)

local notation "D" => DualNumber ℂ

def dualNumbers : Prop :=
  IsUnitalBanach D ∧
  Module.finrank ℂ D = 2 ∧
  (∀ a b : ℂ, element a b = algebraMap ℂ D a + b • ε) ∧
  (∀ a b : ℂ, ‖element a b‖ = ‖a‖ + ‖b‖) ∧
  (∃ χ : Character D, (∀ x : D, χ.val x = x.fst) ∧ ∀ ψ : Character D, ψ = χ) ∧
  (ε : D) ≠ 0 ∧ transform D ε = 0 ∧
  (∀ a b : ℂ, IsUnit (element a b) ↔ a ≠ 0) ∧
  (∀ a b : ℂ, a ≠ 0 →
    element a b * element a⁻¹ (-(a⁻¹ ^ 2) * b) = 1 ∧
    element a⁻¹ (-(a⁻¹ ^ 2) * b) * element a b = 1) ∧
  Banach.spectrum D ε = {0} ∧ radius D ε = 0 ∧ ‖(ε : D)‖ = 1

end Specs.IndexGeometry.AN10.C01.DualNumbers
