import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.OrientationSignSystem
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.AlexanderDuality

/-! The covering and orientation transport on the geometric real projective plane. -/

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace Top03Specs.ProjectivePlaneOrientationCover

open P202Specs.LocalOrientation P202Specs.Topology
open P202Specs.RelativeSingularChains
open Top03Specs.OrientationSignSystem

abbrev Sphere := (P202Specs.SpheresDisks.sphere 2 : Type)
abbrev Plane := P202Specs.RealProjectiveHomology.Space 2
abbrev q := P202Specs.RealProjectiveHomology.quotientMap 2
abbrev antipode := P202Specs.RealProjectiveHomology.antipodal 2

abbrev ManifoldType := Manifold 2 Plane

/-- The ratio charts on the actual antipodal quotient. -/
def manifold : ManifoldType :=
  forgetSmooth (P202.Cohomology.RealProjectiveRing.smoothProjectiveManifold 2)

abbrev sphereOrientation :=
  P202.AlexanderDuality.sphereOrientation ℤ 2 (by decide)

def closedConnected : Prop :=
  CompactSpace Plane ∧ PathConnectedSpace Plane

def quotientCovering : Prop :=
  Covering q ∧ ∀ y : Plane, Nonempty ({x : Sphere // q x = y} ≃ Bool)

/-- The actual map of deleted-point pairs on an injective neighborhood of `q`. -/
def sheetPointMap (U : Set Sphere) (hU : Set.InjOn q U) (x : U) :
    localPair U x ⟶ localPair Plane (q x.val) where
  map := TopCat.ofHom ⟨fun z => q z.val, q.hom.continuous.comp continuous_subtype_val⟩
  mapsTo := fun z hz he => hz (Subtype.ext (hU z.property x.property he))

/-- The lift of the ordinary sphere orientation through the map on local homology. -/
def PushesOrientation (e : Sphere ≃ₜ IntegralCover manifold) : Prop :=
  ∀ (U : Set Sphere) (_ : IsOpen U) (hU : Set.InjOn q U) (x : U)
    (a : LocalGroup ℤ U x 2),
    ((relativeHomologyFunctor ℤ ℤ 2).map (openLocalInclusion U x)) a =
      sphereOrientation.val x.val →
    HEq ((relativeHomologyFunctor ℤ ℤ 2).map (sheetPointMap U hU x) a)
      (e x.val).2.val

/-- An equivariant homeomorphism over the actual quotient, given on local homology
by pushing forward the fixed orientation of the sphere. -/
def coverIdentification : Prop :=
  ∃ e : Sphere ≃ₜ IntegralCover manifold,
    (∀ x, projection manifold (e x) = q x) ∧
    (∀ x, e (antipode x) = sheetSwap manifold (e x)) ∧ PushesOrientation e

def CrossesSheets (x : Sphere) (p : Path (q x) (q x)) : Prop :=
  ∃ L : C(unitInterval, Sphere), (∀ t, q (L t) = p t) ∧ L 0 = x ∧ L 1 = antipode x

def antipodalLoops : Prop :=
  ∀ x : Sphere, ∃ p : Path (q x) (q x), CrossesSheets x p

/-- Every loop lifting from a point to its antipode acts by negation on the
actual orientation system. The fiber equality also records the local homology model. -/
def monodromy : Prop :=
  ∃ h : ∀ y, LocalSystem.fiber (system manifold) y = fiber 2 y,
    ∀ (x : Sphere) (p : Path (q x) (q x)), CrossesSheets x p →
      ∀ a : LocalSystem.fiber (system manifold) (q x),
        fiberIso manifold (q x) (h (q x))
          (LocalSystem.transport (system manifold) (Path.Homotopic.Quotient.mk p) a) =
          -(fiberIso manifold (q x) (h (q x)) a)

end Top03Specs.ProjectivePlaneOrientationCover
