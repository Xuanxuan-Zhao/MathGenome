import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorus
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Geo05.MPeriodicSpec

open MTorusSpec (E T PlaneNorm proj haar dualNorm)

/-- Real square-integrable functions on the common probability torus. -/
abbrev TorusL2 : Type := Lp ℝ 2 haar

/-- Euclidean square-integrable vector fields on the common probability torus. -/
abbrev TorusVectorL2 : Type := Lp (EuclideanSpace ℝ (Fin 2)) 2 haar

/-- Choose the representative of a torus point in the cell `(0,1]²`. -/
def torusRepresentative (x : T) : E :=
  (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 => 0) x).val

/-- Smooth tests are real functions whose lifts to the coordinate plane are smooth. -/
def IsSmoothPeriodic (φ : T → ℝ) : Prop :=
  ContDiff ℝ ∞ (φ ∘ proj)

/-- Evaluate the derivative of the lift on the chosen coordinate unit vector. -/
def periodicPartial (φ : T → ℝ) (i : Fin 2) (x : T) : ℝ :=
  fderiv ℝ (φ ∘ proj) (torusRepresentative x) (Pi.single i 1)

/-- The weak derivative identities against all smooth periodic tests. -/
def HasDistributionalGradient (f : TorusL2) (G : TorusVectorL2) : Prop :=
  ∀ (φ : T → ℝ), IsSmoothPeriodic φ → ∀ i : Fin 2,
    (∫ x, WithLp.ofLp (G x) i * φ x ∂haar) =
      -(∫ x, f x * periodicPartial φ i x ∂haar)

/-- The periodic `W¹,²` membership predicate on real `L²`. -/
def IsPeriodicSobolev (f : TorusL2) : Prop :=
  ∃ G : TorusVectorL2, HasDistributionalGradient f G

/-- The squared dual-norm energy of a field in coordinate representation. -/
def fieldEnergy (F : PlaneNorm) (G : TorusVectorL2) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, (dualNorm F (WithLp.ofLp (G x))) ^ 2 ∂haar

def TorusL2Type := Type
def TorusVectorL2Type := Type
def TorusRepresentativeType := T → E
def IsSmoothPeriodicType := (T → ℝ) → Prop
def periodicPartialType := (T → ℝ) → Fin 2 → T → ℝ
def HasDistributionalGradientType := TorusL2 → TorusVectorL2 → Prop
def IsPeriodicSobolevType := TorusL2 → Prop
def fieldEnergyType := PlaneNorm → TorusVectorL2 → ℝ

def RepresentativeProjects : Prop :=
  ∀ x : T, proj (torusRepresentative x) = x

def PartialOnLifts : Prop :=
  ∀ (φ : T → ℝ) (i : Fin 2) (x : E),
    periodicPartial φ i (proj x) = fderiv ℝ (φ ∘ proj) x (Pi.single i 1)

end Geo05.MPeriodicSpec
