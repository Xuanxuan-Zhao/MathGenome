import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomOpenDescent

noncomputable section
open CategoryTheory HomologicalComplex IndexGeometry.TOP05.OrdinarySpec
namespace IndexGeometry.TOP08.ThomLocalComparison
open ThomFamily ThomAcyclicModels.Spec ThomOpenDescent.Expected
universe u
set_option backward.isDefEq.respectTransparency false
variable {A X : TopCat.{u}}

def forgetPoint (p : C(A,X)) (x : X) :
    Square (pull p (point x).hom.hom) (atPoint p x) :=
  ⟨⟨fun z => ⟨z.val.2,z.property.symm⟩,continuous_subtype_val.snd.subtype_mk _⟩,
    .id _,fun _ => rfl⟩

def evaluate (p : C(A,X)) (k : ℕ) (x : X) :
    ((diagram p k).obj (point x)).homology 0 ⟶ R (space (atPoint p x)) k :=
  (upHomology k 0 (ThomSectionChains.K (pull p (point x).hom.hom))).hom ≫
    homologyMap (ThomSectionChains.collapse _) (0 + (k : ℤ)) ≫
    push (forgetPoint p x).map (0 + (k : ℤ)) ≫
    eqToHom (congrArg (R (space (atPoint p x))) (zero_add (k : ℤ)))

namespace Spec
def comparison : Prop :=
  ThomFamilySpec.functorial.{u} → ThomFamilySpec.homotopy.{u} →
  ThomFamilySpec.transport.{u} → ThomFamilySpec.baseChange.{u} →
  ThomFamilySpec.quotientCone.{u} →
  ∀ k : ℕ, ∃ F : ∀ {A X : TopCat.{u}} (p : C(A,X)), Spherical p k →
      Orientation p k → (S X ⟶ diagram p k),
    (∀ {A X : TopCat.{u}} (p : C(A,X)) (hp : Spherical p k) (o : Orientation p k) (x : X),
      homologyMap ((F p hp o).app (point x)) 0 ≫ evaluate p k x = (o.localIso x).inv ∧
      QuasiIso ((F p hp o).app (point x))) ∧
    (∀ {A X : TopCat.{u}} (p : C(A,X)), Spherical p k →
      ∀ {U V : Over X} (g : U ⟶ V) (e : ContinuousMap.HomotopyEquiv U.left V.left),
        e.toFun = g.left.hom → QuasiIso ((diagram p k).map g)) ∧
    ∀ {A B X Y : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)}
      (hp : Spherical p k) (hq : Spherical q k) (o : Orientation p k) (o' : Orientation q k)
      (s : Square p q), (∀ x, push (OnFibre s x).map k ≫ (o'.localIso (s.base x)).hom =
        (o.localIso x).hom) →
      ∀ (U : Over X) (i : ℤ),
        homologyMap ((F p hp o).app U ≫ (diagramMap s k).app U) i =
          homologyMap ((F q hq o').app ((Over.map (TopCat.ofHom s.base)).obj U)) i
end Spec
end IndexGeometry.TOP08.ThomLocalComparison
