import MathGenome.Internal.Specs.D07.Ch15.QuadraticTowerIffIntersectionCoordinates
import Mathlib.Algebra.QuadraticDiscriminant

/-! Intersection tests for GEO03-D03-01, using the shared straightedge and compass loci. -/

namespace JointGeometry.IntersectionChoices

open D07.Ch15.StraightedgeCompass

def directionDet (a b c d : Point) : ℝ :=
  (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)

def linearLocus {M : IntermediateField ℚ ℝ} (A B C : M) : Set Point :=
  {p | (A : ℝ) * p.1 + (B : ℝ) * p.2 + (C : ℝ) = 0}

def circleLocus (c : Point) (r : ℝ) : Set Point :=
  {p | squaredDistance p c = r}

def linePoint {M : IntermediateField ℚ ℝ} (a d : M × M) (t : ℝ) : Point :=
  ((a.1 : ℝ) + t * (d.1 : ℝ), (a.2 : ℝ) + t * (d.2 : ℝ))

/-- Here `r` is the squared radius. The same quadratic is used for the
parametrization, the three exact counts, and the coordinate field. -/
def QuadraticSection (M : IntermediateField ℚ ℝ) (L : Set Point)
    (c : Point) (r : ℝ) : Prop :=
  ∃ (a d : M × M) (A B C : M),
    (d.1 ≠ 0 ∨ d.2 ≠ 0) ∧
    L = Set.range (linePoint a d) ∧
    0 < (A : ℝ) ∧
    (∀ t : ℝ, squaredDistance (linePoint a d t) c - r =
      (A : ℝ) * (t * t) + (B : ℝ) * t + (C : ℝ)) ∧
    let Δ := discrim A B C
    ( (Δ : ℝ) < 0 → L ∩ circleLocus c r = ∅ ) ∧
    ( (Δ : ℝ) = 0 →
      ∃ p : Point, L ∩ circleLocus c r = {p} ∧ HasCoordinates M p ) ∧
    ( 0 < (Δ : ℝ) →
      ∃ p q : Point, p ≠ q ∧ L ∩ circleLocus c r = {p, q} ∧
        FiniteDimensional M (sqrtExtension M Δ) ∧
        Module.finrank M (sqrtExtension M Δ) ≤ 2 ∧
        ∀ z ∈ L ∩ circleLocus c r, z.1 ∈ sqrtExtension M Δ ∧ z.2 ∈ sqrtExtension M Δ )

end JointGeometry.IntersectionChoices

namespace Specs.JointGeometry.IntersectionChoices

open D07.Ch15.StraightedgeCompass
open _root_.JointGeometry.IntersectionChoices

def LineLine : Prop :=
  ∀ (M : IntermediateField ℚ ℝ) (S : Set Point) (a b c d : Point),
    (∀ p ∈ S, HasCoordinates M p) →
    (Curve.line a b).Available S → (Curve.line c d).Available S →
    let L := (Curve.line a b).locus
    let K := (Curve.line c d).locus
    (directionDet a b c d ≠ 0 →
      ∃ p : Point, L ∩ K = {p} ∧ HasCoordinates M p) ∧
    (directionDet a b c d = 0 →
      (L = K ↔ a ∈ K) ∧ (Disjoint L K ↔ a ∉ K))

def LineCircle : Prop :=
  ∀ (M : IntermediateField ℚ ℝ) (S : Set Point) (a b c u v : Point),
    (∀ p ∈ S, HasCoordinates M p) →
    (Curve.line a b).Available S → (Curve.circle c u v).Available S →
    QuadraticSection M (Curve.line a b).locus c (squaredDistance u v)

def DistinctCenterCircles : Prop :=
  ∀ (M : IntermediateField ℚ ℝ) (S : Set Point) (c u v e w z : Point),
    (∀ p ∈ S, HasCoordinates M p) →
    (Curve.circle c u v).Available S → (Curve.circle e w z).Available S →
    c ≠ e →
    ∃ A B C : M, (A ≠ 0 ∨ B ≠ 0) ∧
      (∀ p : Point, p ∈ linearLocus A B C ↔
        squaredDistance p c - squaredDistance u v =
        squaredDistance p e - squaredDistance w z) ∧
      (Curve.circle c u v).locus ∩ (Curve.circle e w z).locus =
        linearLocus A B C ∩ circleLocus c (squaredDistance u v) ∧
      QuadraticSection M (linearLocus A B C) c (squaredDistance u v)

def ConcentricCircles : Prop :=
  ∀ (c u v w z : Point),
    let L := (Curve.circle c u v).locus
    let K := (Curve.circle c w z).locus
    (squaredDistance u v = squaredDistance w z → L = K) ∧
    (squaredDistance u v ≠ squaredDistance w z → Disjoint L K)

def ZeroRadius : Prop :=
  ∀ (M : IntermediateField ℚ ℝ) (S : Set Point) (c u v : Point),
    (∀ p ∈ S, HasCoordinates M p) →
    (Curve.circle c u v).Available S → squaredDistance u v = 0 →
    (Curve.circle c u v).locus = {c} ∧ HasCoordinates M c

def DistinctAvailableIntersections : Prop :=
  ∀ (M : IntermediateField ℚ ℝ) (S : Set Point) (k l : Curve),
    (∀ p ∈ S, HasCoordinates M p) →
    k.Available S → l.Available S → k.locus ≠ l.locus →
    (k.locus ∩ l.locus).Finite ∧
      ∀ p ∈ k.locus ∩ l.locus, InQuadraticExtension M p

end Specs.JointGeometry.IntersectionChoices
