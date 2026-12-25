import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The plane-curve objects used in GEO02-D02-04 and GEO02-D02-05. -/
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace Specs.JointGeometry.PlaneCurve

open Specs.SchemeFoundations.RelativeProjectiveSpace (affineProj grading)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (Equation PlaneIdeal fixedChart immersion)
open Specs.SchemeFoundations.ProjHomogeneousQuotients (quotientPiece quotientMapValue)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (Model chart modelTwist signedFrame frameOne)
open _root_.SchemeFoundations.LineBundleSpecs (homToSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A nonzero ternary form of positive degree, before any smoothness
or geometric integrality assumptions. -/
structure Data (k : Type u) [Field k] where
  degree : ℕ
  positive : 0 < degree
  equation : Equation k degree
  nonzero : equation.val ≠ 0

variable {k : Type u} [Field k]

def ideal (C : Data k) : PlaneIdeal k :=
  ⟨Ideal.span {C.equation.val}, Ideal.homogeneous_span _ _ (by
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    exact ⟨C.degree, hf ▸ C.equation.property⟩)⟩

def scheme (C : Data k) : Scheme.{u} :=
  Proj (quotientPiece (ideal C))

def inclusion (C : Data k) : scheme C ⟶ Proj (grading k 2) :=
  quotientMapValue (ideal C)

def structureMap (C : Data k) : scheme C ⟶ Spec (.of k) :=
  inclusion C ≫ (affineProj (.of k) 2).hom

def IsSmooth (C : Data k) : Prop :=
  Smooth (structureMap C)

def IsGeometricallyIntegral (C : Data k) : Prop :=
  GeometricallyIntegral (structureMap C)

def ClosedPoint (C : Data k) : Type u :=
  {x : scheme C // IsClosed ({x} : Set (scheme C))}

abbrev localRing (C : Data k) (P : ClosedPoint C) : CommRingCat.{u} :=
  (scheme C).presheaf.stalk P.val

abbrev residueField (C : Data k) (P : ClosedPoint C) : CommRingCat.{u} :=
  (scheme C).residueField P.val

def residueScalars (C : Data k) (P : ClosedPoint C) : k →+* residueField C P :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (structureMap C).appTop ≫
    (scheme C).Γevaluation P.val).hom

abbrev functionField (C : Data k) [IsIntegral (scheme C)] : CommRingCat.{u} :=
  (scheme C).functionField

def standardOpen (C : Data k) (i : Fin 3) : (scheme C).Opens :=
  inclusion C ⁻¹ᵁ fixedChart k i

/-- The closed projective inclusion in a model equipped with the signed twist coordinates. -/
def modelInclusion (C : Data k) (M : ProjectiveComparison (.of k) 2) :
    scheme C ⟶ (Model M.p).left :=
  immersion (ideal C) M

def twist (C : Data k) (M : ProjectiveComparison (.of k) 2) (m : ℤ) :
    (scheme C).Modules :=
  (Scheme.Modules.pullback (modelInclusion C M)).obj (modelTwist M.p m)

def ambientFrame (M : ProjectiveComparison (.of k) 2) (m : ℤ) (i : Fin 3) :
    Γ(modelTwist M.p m, chart M.G {i}) :=
  signedFrame (frameOne M.D i)
    ((homToSheaf _ _).app (op (chart M.G {i})) (M.T.dualMap i)) m

def modelOpen (C : Data k) (M : ProjectiveComparison (.of k) 2) (i : Fin 3) :
    (scheme C).Opens :=
  modelInclusion C M ⁻¹ᵁ chart M.G {i}

/-- The restriction of the signed coordinate frame on the ambient chart. -/
def chartFrame (C : Data k) (M : ProjectiveComparison (.of k) 2) (m : ℤ) (i : Fin 3) :
    Γ(twist C M m, modelOpen C M i) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (modelInclusion C M)).unit.app
    (modelTwist M.p m)).app (chart M.G {i}) (ambientFrame M m i)

def FrameBijective : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k) (M : ProjectiveComparison (.of k) 2)
    (m : ℤ) (i : Fin 3), Function.Bijective
      (fun a : Γ(scheme C, modelOpen C M i) => a • chartFrame C M m i)

/-- The coefficient of a section in the chosen chart frame. -/
def chartCoefficient (C : Data k) (M : ProjectiveComparison (.of k) 2) (m : ℤ) (i : Fin 3)
    (s : Γ(twist C M m, modelOpen C M i)) : Γ(scheme C, modelOpen C M i) :=
  Function.invFun (fun a : Γ(scheme C, modelOpen C M i) => a • chartFrame C M m i) s

/-- Jets of length `N`, with length zero included. -/
abbrev Jet (C : Data k) (P : ClosedPoint C) (N : ℕ) : Type u :=
  localRing C P ⧸ (IsLocalRing.maximalIdeal (localRing C P)) ^ N

/-- Take the germ of the local-frame coefficient and reduce modulo the `N`th power. -/
def localJet (C : Data k) (M : ProjectiveComparison (.of k) 2) (m : ℤ)
    (P : ClosedPoint C) (i : Fin 3) (h : P.val ∈ modelOpen C M i) (N : ℕ)
    (s : Γ(twist C M m, modelOpen C M i)) : Jet C P N :=
  Ideal.Quotient.mk _ ((scheme C).presheaf.germ _ P.val h (chartCoefficient C M m i s))

def jet (C : Data k) (M : ProjectiveComparison (.of k) 2) (m : ℤ)
    (P : ClosedPoint C) (i : Fin 3) (h : P.val ∈ modelOpen C M i) (N : ℕ)
    (s : Γ(twist C M m, ⊤)) : Jet C P N :=
  localJet C M m P i h N
    ((twist C M m).presheaf.map (homOfLE le_top : modelOpen C M i ⟶ ⊤).op s)


def ComparisonExists : Prop :=
  ∀ (k : Type u) [Field k], Nonempty (ProjectiveComparison (.of k) 2)

def IntegralOfGeometricallyIntegral : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k), IsGeometricallyIntegral C → IsIntegral (scheme C)

def ModelOpenEq : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k) (M : ProjectiveComparison (.of k) 2)
    (i : Fin 3), modelOpen C M i = standardOpen C i

def InclusionClosed : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k), IsClosedImmersion (inclusion C)

def ModelInclusionOverBase : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k) (M : ProjectiveComparison (.of k) 2),
    modelInclusion C M ≫ (Model M.p).hom = structureMap C

def CoefficientSpec : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k) (M : ProjectiveComparison (.of k) 2)
    (m : ℤ) (i : Fin 3) (s : Γ(twist C M m, modelOpen C M i)),
      chartCoefficient C M m i s • chartFrame C M m i = s

abbrev DataType := ∀ (k : Type u) [Field k], Type u
abbrev dataValue : DataType.{u} := @Data
abbrev IdealType := ∀ {k : Type u} [Field k], Data k → PlaneIdeal k
abbrev SchemeType := ∀ {k : Type u} [Field k], Data k → Scheme.{u}
abbrev InclusionType := ∀ {k : Type u} [Field k] (C : Data k),
  scheme C ⟶ Proj (grading k 2)
abbrev StructureMapType := ∀ {k : Type u} [Field k] (C : Data k), scheme C ⟶ Spec (.of k)
abbrev CurvePropertyType := ∀ {k : Type u} [Field k], Data k → Prop
abbrev ClosedPointType := ∀ {k : Type u} [Field k], Data k → Type u
abbrev PointRingType := ∀ {k : Type u} [Field k] (C : Data k), ClosedPoint C → CommRingCat.{u}
abbrev ResidueScalarsType := ∀ {k : Type u} [Field k] (C : Data k) (P : ClosedPoint C),
  k →+* residueField C P
abbrev FunctionFieldType := ∀ {k : Type u} [Field k] (C : Data k) [IsIntegral (scheme C)],
  CommRingCat.{u}
abbrev StandardOpenType := ∀ {k : Type u} [Field k] (C : Data k), Fin 3 → (scheme C).Opens
abbrev ModelInclusionType := ∀ {k : Type u} [Field k] (C : Data k)
  (M : ProjectiveComparison (.of k) 2), scheme C ⟶ (Model M.p).left
abbrev TwistType := ∀ {k : Type u} [Field k] (C : Data k),
  ProjectiveComparison (.of k) 2 → ℤ → (scheme C).Modules
abbrev AmbientFrameType := ∀ {k : Type u} [Field k] (M : ProjectiveComparison (.of k) 2)
  (m : ℤ) (i : Fin 3), Γ(modelTwist M.p m, chart M.G {i})
abbrev ModelOpenType := ∀ {k : Type u} [Field k] (C : Data k),
  ProjectiveComparison (.of k) 2 → Fin 3 → (scheme C).Opens
abbrev ChartFrameType := ∀ {k : Type u} [Field k] (C : Data k) (M : ProjectiveComparison (.of k) 2)
  (m : ℤ) (i : Fin 3), Γ(twist C M m, modelOpen C M i)
abbrev ChartCoefficientType := ∀ {k : Type u} [Field k] (C : Data k)
  (M : ProjectiveComparison (.of k) 2) (m : ℤ) (i : Fin 3),
  Γ(twist C M m, modelOpen C M i) → Γ(scheme C, modelOpen C M i)
abbrev JetType := ∀ {k : Type u} [Field k] (C : Data k), ClosedPoint C → ℕ → Type u
abbrev LocalJetType := ∀ {k : Type u} [Field k] (C : Data k) (M : ProjectiveComparison (.of k) 2)
  (m : ℤ) (P : ClosedPoint C) (i : Fin 3) (_h : P.val ∈ modelOpen C M i) (N : ℕ),
  Γ(twist C M m, modelOpen C M i) → Jet C P N
abbrev GlobalJetType := ∀ {k : Type u} [Field k] (C : Data k) (M : ProjectiveComparison (.of k) 2)
  (m : ℤ) (P : ClosedPoint C) (i : Fin 3) (_h : P.val ∈ modelOpen C M i) (N : ℕ),
  Γ(twist C M m, ⊤) → Jet C P N

end Specs.JointGeometry.PlaneCurve

