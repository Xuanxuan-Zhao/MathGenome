import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.ThomClass
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Category.ModuleCat.Abelian

noncomputable section
open CategoryTheory HomologicalComplex
open P202Specs.RelativeSingularChains P202Specs.ThomClass
namespace JointTopology.Bundles.BFreeSplit
universe u v

/-- Integral relative singular chains on the lifted coordinate space punctured at zero. -/
abbrev fiberChains (r : ℕ) := ordinary ℤ ℤ (modelPair.{u} r)
abbrev integers := ModuleCat.of ℤ (ULift.{u} ℤ)

/-- The generator is the image of 1 under g. The same two maps extend by
R ⊗[ℤ] - to mutually homotopy inverse R-linear maps. -/
def split_type : Prop :=
  ∀ r : ℕ, Nonempty (integers.{u} ≅ (fiberChains.{u} r).homology r) ∧
    ∀ g : integers.{u} ≅ (fiberChains.{u} r).homology r,
    ∃ e : HomotopyEquiv ((single _ (.down ℤ) (r : ℤ)).obj integers.{u}) (fiberChains.{u} r),
      homologyMap e.hom (r : ℤ) =
        (singleObjHomologySelfIso (.down ℤ) (r : ℤ) integers.{u}).hom ≫ g.hom ∧
      ∀ (R : Type v) [CommRing R],
        ∃ _ : (ModuleCat.extendScalars.{0,v,u} (Int.castRingHom R)).Additive,
          let F := (ModuleCat.extendScalars.{0,v,u} (Int.castRingHom R)).mapHomologicalComplex
            (.down ℤ)
          ∃ t : HomotopyEquiv (F.obj ((single _ (.down ℤ) (r : ℤ)).obj integers.{u})) (F.obj (fiberChains.{u} r)),
            t.hom = F.map e.hom ∧ t.inv = F.map e.inv

end JointTopology.Bundles.BFreeSplit
