import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ContractingLinearSystem
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveTwistSheaves

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.ContractedCurveCartierDegree

open _root_.SchemeFoundations.DivisorSpecs
open _root_.SchemeFoundations.LineBundleSpecs (tensor unit)
open ClassicalProjectiveMorphisms (ClassicallyProjective)
open ContractingLinearSystem (HasSelfIntersection)
open SurfaceDivisorIntersection (RepresentsEffective IsCurveDegree)
open RelativeProjectiveSpace (projectiveSpace)
open ProjectiveTwistSheaves (twist)

/-- Local equations of a fixed effective Cartier ideal determine its Cartier divisor. -/
def representedEffectiveDivisor_eqType : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {hI hI' : IsEffectiveCartier I} {D D' : CartierDiv X},
    RepresentsEffective ⟨I, hI⟩ D → RepresentsEffective ⟨I, hI'⟩ D' → D = D'

/-- The Chow self-intersection is the degree of the Cartier line on the given curve. -/
def selfIntersection_restrictionDegreeType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X E : Scheme.{u}}
    [IsIntegral X] [IsIntegral E] (p : X ⟶ Spec (.of k)) [Smooth p],
    ClassicallyProjective p → ∀ (hn : topologicalKrullDim X = 2)
    (i : E ⟶ X) [IsClosedImmersion i], topologicalKrullDim E = 1 →
    ∀ r : ℤ, HasSelfIntersection p hn i r →
    ∃ hE : IsNoetherian E, letI := hE
    ∃ (hI : IsEffectiveCartier i.ker) (D : CartierDiv X),
      RepresentsEffective ⟨i.ker, hI⟩ D ∧
      IsCurveDegree (i ≫ p) ((Scheme.Modules.pullback i).obj (associatedModule D)) r

/-- The negative Cartier line of the specified curve restricts to the first twist. -/
def inverseCartier_on_curveType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X E : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ (hn : topologicalKrullDim X = 2) (i : E ⟶ X) [IsClosedImmersion i]
      (e : Over.mk (i ≫ p) ≅ projectiveSpace (Spec (.of k)) 1),
      HasSelfIntersection p hn i (-1) →
      ∃ (_ : IsIntegral E) (hI : IsEffectiveCartier i.ker) (D : CartierDiv X),
        RepresentsEffective ⟨i.ker, hI⟩ D ∧
        Nonempty ((Scheme.Modules.pullback i).obj (associatedModule (-D)) ≅
          (Scheme.Modules.pullback e.hom.left).obj (twist (.of k) 1 1))

/-- The pulled-back positive and negative Cartier lines tensor to the structure module. -/
def pullback_cartier_inverseType : Prop :=
  ∀ {X T : Scheme.{u}} [IsIntegral X] (b : T ⟶ X) (D : CartierDiv X),
    Nonempty (tensor ((Scheme.Modules.pullback b).obj (associatedModule (-D)))
      ((Scheme.Modules.pullback b).obj (associatedModule D)) ≅ unit T)

end Specs.SchemeFoundations.ContractedCurveCartierDegree
