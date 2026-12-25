import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Klein
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PoincareBall
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_05

set_option autoImplicit false

noncomputable section

namespace JointGeometry.KleinDistanceSpecs

open SmoothManifolds.AtlasData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.ModelPolarData
open SpaceFormSpecs KleinSpecs Set

def centralProjection : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    Set.BijOn (@project n) univ (Metric.ball 0 1)

def geodesicsToChords : Prop := KleinSpecs.geodesicLine_iffType

def fromPoincare : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (p : PoincareBallSpecs.Ball n) (X : Hyperboloid n),
    X.val = PoincareBallSpecs.toHyperboloid p.val →
    project X = (2 / (1 + ‖spatialCoordinates n p.val‖ ^ 2)) • spatialCoordinates n p.val

def toPoincare : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ X : Hyperboloid n,
    spatialCoordinates n (PoincareBallSpecs.fromHyperboloid X.val) =
      (1 + Real.sqrt (1 - ‖project X‖ ^ 2))⁻¹ • project X

def chordQuotient {n : ℕ} (u v x y : E n) : ℝ :=
  (‖x - u‖ * ‖y - v‖) / (‖x - v‖ * ‖y - u‖)

def distanceOnChord : Prop :=
  ∀ {n : ℕ} {S : SmoothManifold n .euclidean (Hyperboloid n)}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)}, 2 ≤ n →
    HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g C →
    ∀ (u v : E n), ‖u‖ = 1 → ‖v‖ = 1 → u ≠ v →
    ∀ (X Y : Hyperboloid n),
      project X ∈ openSegment ℝ u v → project Y ∈ openSegment ℝ u v →
      lengthDistance g X Y = (1 / 2 : ℝ) * |Real.log (chordQuotient u v (project X) (project Y))|

/-- Homogeneous coordinates in the ordered endpoint basis of the chord's
projective completion. The affine slice has coefficients summing to one. -/
def chordPoint (t : ℝ) : Projectivization ℝ (Fin 2 → ℝ) :=
  Projectivization.mk ℝ ![1 - t, t] (by
    intro h
    have h₀ : 1 - t = 0 := congrFun h 0
    have h₁ : t = 0 := congrFun h 1
    linarith)

/-- Map the two homogeneous basis vectors to the time-one endpoint lifts. -/
def chordLift {n : ℕ} (u v : E n) :
    (Fin 2 → ℝ) →ₗ[ℝ] P202.HyperboloidData.Ambient n where
  toFun a := a 0 • ((spatialCoordinates n).symm u, 1) +
    a 1 • ((spatialCoordinates n).symm v, 1)
  map_add' a b := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

/-- The point of the chord's projective completion represented by the time-one
lift of the affine point at parameter `t`. -/
def affineChordPoint {n : ℕ} (u v : E n) (t : ℝ) :
    Projectivization ℝ (LinearMap.range (chordLift u v)) :=
  Projectivization.mk ℝ ((chordLift u v).rangeRestrict ![1 - t, t]) (by
    intro h
    have he := congrArg (fun z : LinearMap.range (chordLift u v) => z.val.2) h
    change (1 - t) * 1 + t * 1 = 0 at he
    linarith)

def chordCrossRatio : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (u v : E n), ‖u‖ = 1 → ‖v‖ = 1 → u ≠ v →
  ∀ (t s : ℝ), t ∈ Ioo (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 →
    AffineMap.lineMap u v t ≠ AffineMap.lineMap u v s →
    CrossRatioSpec.crossRatio
      ![affineChordPoint u v 1, affineChordPoint u v 0, affineChordPoint u v s]
      (affineChordPoint u v t) =
      some (chordQuotient u v (AffineMap.lineMap u v t) (AffineMap.lineMap u v s))

end JointGeometry.KleinDistanceSpecs
