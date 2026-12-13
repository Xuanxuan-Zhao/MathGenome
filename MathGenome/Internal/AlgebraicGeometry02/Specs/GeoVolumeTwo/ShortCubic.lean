import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EllipticData
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo GeoVolumeTwo.Elliptic
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.ShortCubic

def presentations : Prop :=
  ∀ (B : Scheme.{u}) (s : B ⟶ base) (F : Family B) (b : B),
    ∃ V : B.affineOpens, b ∈ V.1 ∧
      ∃ (p : Over.mk (V.1.ι ≫ s) ⟶ U) (C : StandardCharts V.1.toScheme 2)
        (D : PointedCubic p C)
        (e : (baseChange V.1.ι).obj (Over.mk F.π) ≅ D.curve),
        pullback.lift (V.1.ι ≫ F.origin) (𝟙 _) (by simp [F.section_eq]) ≫
          e.hom.left = D.origin.left

def existence : Prop :=
  ∀ (T : Over base.{u}) (p : T ⟶ U) (C : StandardCharts T.left 2),
    Nonempty (PointedCubic p C)

def families : Prop :=
  ∀ (T : Over base.{u}) (p : T ⟶ U) (C : StandardCharts T.left 2)
    (D : PointedCubic p C),
    IsSmoothRelativeCurve D.curve.hom ∧ IsProper D.curve.hom ∧
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T.left),
      IsIntegral ((baseChange g).obj D.curve).left ∧ genus (structureMap D.curve g) = 1

/-- Jacobian criterion on the affine chart over every field and at infinity. -/
def discriminant : Prop :=
  ∀ (K : Type u) [Field K] (a b : K), (6 : K) ≠ 0 →
    (WeierstrassCurve.mk 0 0 0 a b).Δ = -16 * (4*a^3 + 27*b^2) ∧
    ((4*a^3 + 27*b^2 ≠ 0) ↔
      ∀ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → equation a b x y z →
        3*x^2 + a*z^2 ≠ 0 ∨ 2*y*z ≠ 0 ∨ y^2 - 2*a*x*z - 3*b*z^2 ≠ 0)

end Specs.GeoVolumeTwo.ShortCubic
