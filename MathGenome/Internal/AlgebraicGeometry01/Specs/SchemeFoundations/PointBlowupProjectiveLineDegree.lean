import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceDivisorIntersection

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.DivisorSpecs SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.ChowFirstChernAction
open Specs.SchemeFoundations.SurfaceDivisorIntersection

namespace Specs.SchemeFoundations.PointBlowupProjectiveLineDegree

open RelativeProjectiveSpace (PolynomialPieces projectiveSpace)
open ProjTwistingLine (LocalDegreeOne TwistingData pullbackOpen restrictModule standardOpen twisting)
open MvPolynomial

universe u
noncomputable section

def projectiveLineGeometryType : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    let P := projectiveSpace (Spec (.of k)) 1
    IsIntegral P.left ∧ IsNoetherian P.left ∧ topologicalKrullDim P.left = 1

/-- The coordinate section of the shared positive twist has a single simple zero
on the chart of the other coordinate, with residue degree one. -/
def coordinateDivisorType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k],
    let S := Spec (.of k)
    ∀ (A : PolynomialPieces S 1), projectiveSpace S 1 = RelativeProj.relativeProj S A.algebra →
    let P := RelativeProj.relativeProj S A.algebra
    ∀ [IsIntegral P.left] [IsNoetherian P.left],
    let U : S.affineOpens := ⟨⊤, isAffineOpen_top S⟩
    let f : Fin 2 → LocalDegreeOne A.algebra U := fun i ↦ ⟨X i, isHomogeneous_X _ i⟩
    ∃ (G : RelativeProj.Gluing A.algebra P)
      (d : TwistingData G (twisting S A.algebra))
      (hη : genericPoint P.left ∈ standardOpen G U (f 0))
      (x : P.left) (s : RationalSection (twisting S A.algebra))
      (D : CartierDiv P.left) (W : WeilDiv P.left),
      ProjTwistingLine.gluingModel A.algebra = some G ∧
      x ∈ standardOpen G U (f 1) ∧
      IsClosed ({x} : Set P.left) ∧ P.hom.residueDegree x = 1 ∧
      s.val = germ (genericPoint P.left) hη
        (restrictModule (ProjTwistingLine.standardOpen_le G U (f 0)) (d.sections U (f 0))) ∧
      IsSectionDivisor s D ∧ IsDivisorCycle D W ∧
      (∀ y : P.left, W.val y = @ite ℤ (y = x) (Classical.propDecidable _) 1 0)

/-- The two restriction degrees are intrinsic to the projective line over the
field and are computed for the actual shared twisting module. -/
def projectiveLineDegreesType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k],
    let S := Spec (.of k)
    ∀ (A : PolynomialPieces S 1), projectiveSpace S 1 = RelativeProj.relativeProj S A.algebra →
    let P := RelativeProj.relativeProj S A.algebra
    ∃ (hI : IsIntegral P.left) (hN : IsNoetherian P.left),
      letI := hI
      letI := hN
      IsCurveDegree P.hom (dual (twisting S A.algebra)) (-1) ∧
      IsCurveDegree P.hom (unit P.left) 0

/-- Pulling a line module back along an isomorphism over the field preserves its degree. -/
def curveDegreeTransportType : Prop :=
  ∀ {k : Type u} [Field k] {C B : Scheme.{u}}
    [IsIntegral C] [IsIntegral B] [IsNoetherian C] [IsNoetherian B]
    (p : C ⟶ Spec (.of k)) (q : B ⟶ Spec (.of k))
    (e : C ≅ B), e.hom ≫ q = p →
    ∀ (L : B.Modules) (M : C.Modules),
      Nonempty (M ≅ (Scheme.Modules.pullback e.hom).obj L) →
      ∀ n : ℤ, IsCurveDegree q L n → IsCurveDegree p M n

end

end Specs.SchemeFoundations.PointBlowupProjectiveLineDegree
