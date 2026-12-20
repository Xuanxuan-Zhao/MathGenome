import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Models
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.GlobalReflections

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.QuadricReflections

open P202.SpaceFormData P202.HyperboloidData
open SmoothManifolds.MapData SmoothManifolds.TangentData
open Specs.Geo0702.Core.Models Specs.Geo0702.Holonomy.Reflection

/-- At radius one these become the two ambient formulas in D01.07. -/
def sphericalFormula {n : ℕ} (a : ℝ) (p y : E (n + 1)) : E (n + 1) :=
  (2 * inner ℝ y p / a ^ 2) • p - y

def hyperbolicFormula {n : ℕ} (a : ℝ) (p y : Ambient n) : Ambient n :=
  (-2 * lorentz y p / a ^ 2) • p - y

def SphericalAmbientReflection : Prop :=
  ∀ {n : ℕ} {a : ℝ}, 0 < a → ∀ p : Sphere n a,
    (∀ x y, inner ℝ (sphericalFormula a p.val x) (sphericalFormula a p.val y) =
      inner ℝ x y) ∧
    Function.Involutive (sphericalFormula a p.val) ∧
    Set.MapsTo (sphericalFormula a p.val) (Metric.sphere 0 a) (Metric.sphere 0 a) ∧
    sphericalFormula a p.val p.val = p.val ∧
    ∀ v, inner ℝ p.val v = 0 → sphericalFormula a p.val v = -v

def HyperbolicAmbientReflection : Prop :=
  ∀ {n : ℕ} {a : ℝ}, 0 < a → ∀ p : Hyperboloid n a,
    (∀ x y, lorentz (hyperbolicFormula a p.val x) (hyperbolicFormula a p.val y) =
      lorentz x y) ∧
    Function.Involutive (hyperbolicFormula a p.val) ∧
    Set.MapsTo (hyperbolicFormula a p.val) (upperSheet n a) (upperSheet n a) ∧
    hyperbolicFormula a p.val p.val = p.val ∧
    ∀ v ∈ tangentPlane p.val, hyperbolicFormula a p.val v = -v

/-- One literal round model, on which the formula works at every centre. -/
def SphericalReflections : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a →
    ∃ (A : EuclideanModel (n + 1)) (B : SphericalModel n a A),
      ∀ p : Sphere n a,
        ∃ s : Diffeomorph B.manifold.smoothStructure.val B.manifold.smoothStructure.val,
          IsGlobalInvolutiveReflectionValue B.metric p s ∧
          (∀ q, (s.toEquiv q).val = sphericalFormula a p.val q.val) ∧
          ∀ (q : Sphere n a) (v : TangentSpace B.manifold q),
            sphericalDifferentialValue B (s.toEquiv q)
                (SmoothManifolds.differential B.manifold B.manifold
                  s.toEquiv s.contDiff_toFun q v) =
              sphericalFormula a p.val (sphericalDifferentialValue B q v)

/-- The reflected point and tangent vector are given in literal ambient coordinates. -/
def HyperbolicReflections : Prop :=
  ∀ {n : ℕ} {a : ℝ}, 0 < a → ∀ (B : HyperboloidModel n a) (p : Hyperboloid n a),
    ∃ s : Diffeomorph B.manifold.smoothStructure.val B.manifold.smoothStructure.val,
      IsGlobalInvolutiveReflectionValue B.metric p s ∧
      (∀ q, (s.toEquiv q).val = hyperbolicFormula a p.val q.val) ∧
      ∀ (q : Hyperboloid n a) (v : TangentSpace B.manifold q),
        hyperboloidDifferentialValue B.manifold (s.toEquiv q)
            (SmoothManifolds.differential B.manifold B.manifold
              s.toEquiv s.contDiff_toFun q v) =
          hyperbolicFormula a p.val (hyperboloidDifferentialValue B.manifold q v)

end Specs.Geo0702.Holonomy.QuadricReflections
