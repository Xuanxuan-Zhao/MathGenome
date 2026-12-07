import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothSurfaceComponents
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCharts
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTwistingLine

/-! The whole exceptional scheme and its negative twist for an affine point blowup. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Specs.SchemeFoundations.SmoothSurfaceComponents (pointIdeal)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (E e π exceptionalIdeal idealModule)
open Specs.SchemeFoundations.RelativeProjectiveSpace (PolynomialPieces projectiveSpace)
open Specs.SchemeFoundations.RelativeProj (relativeProj)
open Specs.SchemeFoundations.ProjTwistingLine (twisting)
open SchemeFoundations.LineBundleSpecs (dual)

namespace Specs.SchemeFoundations.AffinePointBlowupExceptionalLine

universe u

/-- A closed point on a smooth surface has codimension two in its component. -/
def ClosedPointCoheightStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s],
    (∀ C : irreducibleComponents X, topologicalKrullDim ↥C.1 = 2) →
    ∀ (x : X), IsClosed ({x} : Set X) →
      @Order.coheight X (specializationOrder X).toPreorder x = 2

/-- The corresponding point in every affine neighbourhood is closed and has
the same codimension. -/
def AffineNeighbourhoodCoheightStatement : Prop :=
  ∀ {X : Scheme.{u}} (x : X) (U : X.affineOpens) (hxU : x ∈ U.1),
    IsClosed ({x} : Set X) →
    let q : U.1.toScheme := ⟨x, hxU⟩
    IsClosed ({q} : Set U.1.toScheme) ∧
      @Order.coheight U.1.toScheme (specializationOrder U.1.toScheme).toPreorder q =
        @Order.coheight X (specializationOrder X).toPreorder x

/-- The full inverse-image exceptional subscheme is the shared projective line
over the ground field. The restriction of the dual of the exceptional ideal is
the pullback of the dual of the polynomial positive twist. -/
def ExceptionalLineStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsAffine X]
    (s : X ⟶ Spec (.of k)) [Smooth s] (x : X), IsClosed ({x} : Set X) →
    @Order.coheight X (specializationOrder X).toPreorder x = 2 →
    let I := pointIdeal x
    let S := Spec (.of k)
    ∃ (A : PolynomialPieces S 1),
      projectiveSpace S 1 = relativeProj S A.algebra ∧
      ∃ F : E I ≅ (relativeProj S A.algebra).left,
        F.hom ≫ (relativeProj S A.algebra).hom = e I ≫ π I ≫ s ∧
        Nonempty ((Scheme.Modules.pullback (e I)).obj (dual (idealModule (exceptionalIdeal I))) ≅
          (Scheme.Modules.pullback F.hom).obj (dual (twisting S A.algebra)))

end Specs.SchemeFoundations.AffinePointBlowupExceptionalLine
