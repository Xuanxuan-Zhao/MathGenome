import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_EllipticDefs
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DegreeOfCurvePullback

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped WeierstrassCurve.Affine

universe u

namespace Specs.JointGeometry.ShortWeierstrass.CurveDegree

open SchemeFoundations.Specs.IntegralCurves
open ShortWeierstrass

variable {k : Type u} [Field k]
attribute [local instance] Classical.decEq

/-- The function-field degree of a dominant self-map, extended by zero to constant maps. -/
def morphismDegree (E : Data k) [IsIntegral (scheme E)]
    (f : scheme E ⟶ scheme E) : ℕ := by
  classical
  exact if h : IsDominant f then
    letI : IsDominant f := h
    let a := (genericStalkMap f).hom.toAlgebra
    @Module.finrank (scheme E).functionField (scheme E).functionField _ _ a.toModule
  else 0

/-- Composition in order of application. -/
def compEndomorphism {E : Data k} (f g : Endomorphism E) : Endomorphism E where
  hom := f.hom ≫ g.hom
  over_base := by rw [Category.assoc, g.over_base, f.over_base]
  mapPoint := by
    intro L _ _
    exact (g.mapPoint L).comp (f.mapPoint L)
  realizes := by
    intro L _ _ P
    rw [← Category.assoc, f.realizes, g.realizes]
    rfl

def idEndomorphism (E : Data k) : Endomorphism E where
  hom := 𝟙 _
  over_base := Category.id_comp _
  mapPoint := by
    intro L _ _
    exact AddMonoidHom.id (Point E L)
  realizes := by
    intro L _ _ P
    exact Category.comp_id _

def MorphismDegreeType := declarationType (@morphismDegree.{u})
def CompEndomorphismType := declarationType (@compEndomorphism.{u})
def IdEndomorphismType := declarationType (@idEndomorphism.{u})

def Positive : Prop :=
  ∀ {k : Type u} [Field k] (E : Data k) [IsIntegral (scheme E)]
    (f : scheme E ⟶ scheme E), f ≫ structureMap E = structureMap E →
    nonconstant f → 0 < morphismDegree E f

def FiniteLocallyFreeRank : Prop :=
  ∀ {k : Type u} [Field k] (E : Data k) [IsIntegral (scheme E)]
    (f : scheme E ⟶ scheme E), f ≫ structureMap E = structureMap E →
    nonconstant f → IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f ∧
      ∀ y : scheme E, f.finrank y = morphismDegree E f

/-- At each closed target point the degree is the sum of the orders of
the pullback of an arbitrary uniformizer, over the actual scheme fibre. -/
def FibreOrders : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (E : Data k) [IsIntegral (scheme E)]
    (f : scheme E ⟶ scheme E), f ≫ structureMap E = structureMap E →
    nonconstant f → ∃ hN : IsLocallyNoetherian (scheme E),
    letI := hN
    ∀ (y : scheme E), IsClosed ({y} : Set (scheme E)) →
    ({x : scheme E | f x = y} : Set (scheme E)).Finite ∧
      ∀ (t : (scheme E).presheaf.stalk y),
        Ideal.span {t} = IsLocalRing.maximalIdeal ((scheme E).presheaf.stalk y) →
        (∑ᶠ x : {x : scheme E // f x = y},
          Scheme.ord (algebraMap ((scheme E).presheaf.stalk x.val)
            (scheme E).functionField
            (f.stalkMap x.val
              ((eqToHom (congrArg (scheme E).presheaf.stalk x.property.symm)).hom t)))
            x.val) = (morphismDegree E f : ℤ)

def MorphismDegreeComp : Prop :=
  ∀ {k : Type u} [Field k] (E : Data k) [IsIntegral (scheme E)]
    (f g : scheme E ⟶ scheme E), f ≫ structureMap E = structureMap E →
    g ≫ structureMap E = structureMap E →
    morphismDegree E (f ≫ g) = morphismDegree E f * morphismDegree E g

def EndomorphismDegreeEq : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (E : Data k) [IsIntegral (scheme E)]
    (f : Endomorphism E), degree f = morphismDegree E f.hom

def EndomorphismPositive : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (E : Data k) [IsIntegral (scheme E)]
    (f : Endomorphism E), f.hom ≠ zeroMorphism E → 0 < degree f

def EndomorphismDegreeComp : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (E : Data k) [IsIntegral (scheme E)]
    (f g : Endomorphism E), degree (compEndomorphism f g) = degree f * degree g

def EndomorphismDegreeId : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (E : Data k) [IsIntegral (scheme E)],
    degree (idEndomorphism E) = 1

end Specs.JointGeometry.ShortWeierstrass.CurveDegree
