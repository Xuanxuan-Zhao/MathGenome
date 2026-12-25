import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_NestedChords
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_StandardConic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Homogeneous coordinates for the strictly nested ellipse construction. -/

set_option linter.checkUnivs false

namespace JointGeometry.Specs.GEO03.Poncelet.Biquadratic

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Parameter := Fin 2 → ℝ
abbrev Homogeneous := Fin 3 → ℝ
abbrev ParameterLine := Projectivization ℝ Parameter
abbrev ProjectivePlane := Projectivization ℝ Homogeneous

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

noncomputable def vector (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

noncomputable def affineLift (p : Plane) : Homogeneous := ![p 0, p 1, 1]

/-- Homogeneous extension of an affine change of coordinates, with infinity at z = 0. -/
noncomputable def extend (f : Plane ≃ᵃ[ℝ] Plane) (x : Homogeneous) : Homogeneous :=
  let y := f.linear (vector (x 0) (x 1)) + x 2 • f 0
  ![y 0, y 1, x 2]

noncomputable def circleEval (x : Homogeneous) : ℝ := x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2

/-- Coordinates for an ellipse f in the projective completion defined by the frame K. -/
noncomputable def ellipseEval (K f : Plane ≃ᵃ[ℝ] P) (x : Homogeneous) : ℝ :=
  circleEval (extend (K.trans f.symm) x)

noncomputable def circlePoint (s : Parameter) : Plane :=
  vector ((s 0 ^ 2 - s 1 ^ 2) / (s 0 ^ 2 + s 1 ^ 2))
    (2 * s 0 * s 1 / (s 0 ^ 2 + s 1 ^ 2))

noncomputable def point (K : Plane ≃ᵃ[ℝ] P) (s : Parameter) : P := K (circlePoint s)

/-- Takes (x,y,z) on the standard conic to (x-z,2y,x+z) on the circle. -/
noncomputable def circleTransform (x : Homogeneous) : Homogeneous :=
  ![x 0 - x 2, 2 * x 1, x 0 + x 2]

noncomputable def standardChord (s t : Parameter) : Homogeneous :=
  ![s 1 * t 1, -(s 0 * t 1 + s 1 * t 0), s 0 * t 0]

/-- The covector in the outer chart, scaled by -2 after inverse transpose. -/
noncomputable def chord (s t : Parameter) : Homogeneous :=
  ![s 0 * t 0 - s 1 * t 1, s 0 * t 1 + s 1 * t 0, -(s 0 * t 0 + s 1 * t 1)]

noncomputable def pairing (l x : Homogeneous) : ℝ := l 0 * x 0 + l 1 * x 1 + l 2 * x 2

noncomputable def pullback (f : Plane ≃ᵃ[ℝ] Plane) (l : Homogeneous) : Homogeneous :=
  ![pairing l (extend f ![1, 0, 0]), pairing l (extend f ![0, 1, 0]),
    pairing l (extend f ![0, 0, 1])]

noncomputable def innerChord (K C : Plane ≃ᵃ[ℝ] P) (s t : Parameter) : Homogeneous :=
  pullback (C.trans K.symm) (chord s t)

/-- The dual of the unit-circle form is given by the same diagonal matrix. -/
noncomputable def Q (K C : Plane ≃ᵃ[ℝ] P) (s t : Parameter) : ℝ :=
  circleEval (innerChord K C s t)

noncomputable def A (K C : Plane ≃ᵃ[ℝ] P) (s : Parameter) : ℝ := Q K C s ![0, 1]
noncomputable def D (K C : Plane ≃ᵃ[ℝ] P) (s : Parameter) : ℝ := Q K C s ![1, 0]
noncomputable def B (K C : Plane ≃ᵃ[ℝ] P) (s : Parameter) : ℝ :=
  Q K C s ![1, 1] - A K C s - D K C s

noncomputable def discriminant (K C : Plane ≃ᵃ[ℝ] P) (s : Parameter) : ℝ :=
  B K C s ^ 2 - 4 * A K C s * D K C s

def AffineExtension : Prop :=
  ∀ f : Plane ≃ᵃ[ℝ] Plane, (∃ E : Homogeneous ≃ₗ[ℝ] Homogeneous, ∀ x, E x = extend f x) ∧
    (∀ p, extend f (affineLift p) = affineLift (f p)) ∧
    ∀ l x, pairing (pullback f l) x = pairing l (extend f x)

def EllipseCompletion : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K f : Plane ≃ᵃ[ℝ] P),
    (∀ p, ellipseEval K f (affineLift (K.symm p)) = 0 ↔ p ∈ boundary f) ∧
    ∀ x : Homogeneous, x ≠ 0 → ellipseEval K f x = 0 → x 2 ≠ 0

/-- Every nonzero vector on the projective ellipse represents an affine boundary point. -/
def HomogeneousEllipse : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K f : Plane ≃ᵃ[ℝ] P) (x : Homogeneous), x ≠ 0 →
    (ellipseEval K f x = 0 ↔ ∃ p ∈ boundary f,
      ∃ z : ℝ, z ≠ 0 ∧ x = z • affineLift (K.symm p))

def Parametrization : Prop :=
  ∃ (E : Homogeneous ≃ₗ[ℝ] Homogeneous) (F : ParameterLine ≃ Metric.sphere (0 : Plane) 1),
    (∀ x, E x = circleTransform x) ∧
    (∀ (s : Parameter) (hs : s ≠ 0), (F (Projectivization.mk ℝ s hs)).val = circlePoint s) ∧
    ∀ p, ProjectiveSpec.projectivity E (StandardConicSpec.parametrization p) =
      Projectivization.mk ℝ (affineLift (F p).val) (by
        intro h
        exact one_ne_zero (congrFun h 2 : (1 : ℝ) = 0))

def SmoothCharts : Prop :=
  ContDiff ℝ ⊤ (fun r : ℝ => circlePoint ![1, r]) ∧
  ContDiff ℝ ⊤ (fun r : ℝ => circlePoint ![r, 1])

def ChordFormula : Prop :=
  (∀ s t x, pairing (chord s t) (circleTransform x) = -2 * pairing (standardChord s t) x) ∧
  ∀ s t : Parameter, s ≠ 0 → t ≠ 0 →
    chord s t ≠ 0 ∧ pairing (chord s t) (affineLift (circlePoint s)) = 0 ∧
      pairing (chord s t) (affineLift (circlePoint t)) = 0

def DiagonalTangent : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K : Plane ≃ᵃ[ℝ] P) (s : Parameter), s ≠ 0 →
    {p | pairing (chord s s) (affineLift (K.symm p)) = 0} = tangentLine K (circlePoint s)

def DualTangency : Prop :=
  ∀ l : Homogeneous, l ≠ 0 →
    (circleEval l = 0 ↔ ∃ u ∈ Metric.sphere (0 : Plane) 1,
      ∀ z : Plane, pairing l (affineLift z) = 0 ↔ @inner ℝ Plane _ u z = 1)

def TangencyCriterion : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K C : Plane ≃ᵃ[ℝ] P), StrictlyNested K C →
    ∀ s t : Parameter, s ≠ 0 → t ≠ 0 →
      (Q K C s t = 0 ↔ TangentChord C (point K s) (point K t))

def PolynomialData : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K C : Plane ≃ᵃ[ℝ] P),
    (∀ s t, Q K C s t = Q K C t s) ∧
    (∀ s t, Q K C s t = A K C s * t 1 ^ 2 + B K C s * t 0 * t 1 + D K C s * t 0 ^ 2) ∧
    (∀ a b : ℝ, ∀ s t, Q K C (a • s) (b • t) = a ^ 2 * b ^ 2 * Q K C s t) ∧
    (∃ a b c d e : ℝ, ∀ s, discriminant K C s =
      a * s 0 ^ 4 + b * s 0 ^ 3 * s 1 + c * s 0 ^ 2 * s 1 ^ 2 + d * s 0 * s 1 ^ 3 +
        e * s 1 ^ 4) ∧
    ∀ (r : ℝ) s, discriminant K C (r • s) = r ^ 4 * discriminant K C s

def TwoProjectiveRoots : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K C : Plane ≃ᵃ[ℝ] P), StrictlyNested K C → ∀ s : Parameter, s ≠ 0 →
      ∃ p q : ParameterLine, p ≠ q ∧
        ∀ (t : Parameter) (ht : t ≠ 0),
          Q K C s t = 0 ↔ Projectivization.mk ℝ t ht = p ∨ Projectivization.mk ℝ t ht = q

def PositiveDiscriminant : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K C : Plane ≃ᵃ[ℝ] P), StrictlyNested K C → ∀ s : Parameter, s ≠ 0 →
      0 < discriminant K C s

def CirclePointType := Parameter → Plane

def PointType := ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
  (Plane ≃ᵃ[ℝ] P) → Parameter → P

def ChordType := Parameter → Parameter → Homogeneous

def InnerChordType := ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
  (Plane ≃ᵃ[ℝ] P) → (Plane ≃ᵃ[ℝ] P) → Parameter → Parameter → Homogeneous

def EllipseEvalType := ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
  (Plane ≃ᵃ[ℝ] P) → (Plane ≃ᵃ[ℝ] P) → Homogeneous → ℝ

def BiquadraticType := ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
  (Plane ≃ᵃ[ℝ] P) → (Plane ≃ᵃ[ℝ] P) → Parameter → Parameter → ℝ

def CoefficientType := ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
  (Plane ≃ᵃ[ℝ] P) → (Plane ≃ᵃ[ℝ] P) → Parameter → ℝ

end JointGeometry.Specs.GEO03.Poncelet.Biquadratic
