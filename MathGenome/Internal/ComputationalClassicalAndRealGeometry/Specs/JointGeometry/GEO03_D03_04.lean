import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_ConfigurationSample
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CubeObstruction

namespace JointGeometry.RealRealizabilitySpec

open ConfigurationSampleSpec RealizationSpec OrderedRing
open Specs.CAD.Truth (realPoint)
open Specs.CAD.Verify (Backend Schedule RawTree RawSample)
open Specs.CADQE (ComputesTrees)
open _root_.JointGeometry.Specs (RealAlgebraic)

def DecisionType :=
  ∀ {p l : ℕ}, Backend → (Schedule 0 → RawTree 0) → Input p l → Bool

/-- The positive answer is obtained from the same run that produces the exact witness. -/
def decision : DecisionType :=
  fun B run G => (solve B run G).isSome

/-- Encode an incidence problem with no orientation constraints. -/
def incidenceInput {p l : ℕ} (G : RationalConfiguration p l) : Input p l :=
  ⟨G, fun k j => if k = j then 1 else 0, []⟩

def IncidenceInputType := ∀ {p l : ℕ}, RationalConfiguration p l → Input p l

def IncidenceInputCorrect : Prop :=
  ∀ {p l} (G : RationalConfiguration p l),
    (incidenceInput G).ChartMatches (LinearEquiv.refl ℝ _) ∧
    ∀ a : Assignment ℝ (Fin p) (Fin l),
      IsOrientedRealization (incidenceInput G).realGeometry (LinearEquiv.refl ℝ _)
        (incidenceInput G).orientations a ↔ IsRealization (incidenceInput G).realGeometry a

/-- An exact solver for finite rational input. With orientation constraints, the chart
matrix is part of the rational data. The accepted sample records all coordinates
as rational polynomial isolators. Projecting away the auxiliary scalars yields
homogeneous representatives of the points and lines. The independent checker
tests the polynomial system on any proposed sample. -/
def ExactDecisionAndWitnesses : Prop :=
  ∃ (B : Backend) (run : Schedule 0 → RawTree 0),
    Nonempty B.Exact ∧ ComputesTrees B run ∧
    (∀ {p l} (G : Input p l) (chart : OrientedChart ℝ), G.ChartMatches chart →
      (decision B run G = true ↔
        ∃ a, IsOrientedRealization G.realGeometry chart G.orientations a) ∧
      ∀ s, solve B run G = some s →
        checkSample B G s = true ∧
        ∃ a : Fin (arity G) → RealAlgebraic,
          ValidSample G s a ∧ Realizes G chart (representatives (G := G) (realPoint a))) ∧
    (∀ {p l} (G : Input p l) (chart : OrientedChart ℝ), G.ChartMatches chart →
      ∀ s : RawSample (arity G),
      checkSample B G s = true ↔
        ∃ a : Fin (arity G) → RealAlgebraic,
          ValidSample G s a ∧ (matrix G).realize (algebraMap ℚ ℝ) (realPoint a) ∧
            Realizes G chart (representatives (G := G) (realPoint a)))

/-- The specified rational frame, the two products and the sum of the two units
form a single incidence problem. Its real realizations all force a nonconstructible
first affine coordinate at point 4. The starting points account for the finite
fixed data in this chart, and the ideal fixed points specify rational directions. -/
def FramedCubicExample : Prop :=
  CubeObstructionSpec.realRealization ∧
  CubeObstructionSpec.noRationalRealization ∧
  CubeObstructionSpec.initialDataRational ∧
  CubeObstructionSpec.fixedPointsInChart ∧
  CubeObstructionSpec.forcedCoordinateUnobtainable

def ExactRealRealizability : Prop :=
  ExactDecisionAndWitnesses ∧ FramedCubicExample

end JointGeometry.RealRealizabilitySpec
