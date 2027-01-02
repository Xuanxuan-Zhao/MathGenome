import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_6
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.SpheresDisks

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open CategoryTheory JointTopology BOrientationSpec BundleOrientationSpec
  ThomSpec ThomClassSpec LocalSystems
open Top03Specs.LocalSingular (vertex)
open scoped TensorProduct
namespace IndexGeometry.TOP05.OrdinaryThomSpec
universe w

/-- The coefficient trivialization sends the positive generator to one.
The right product is read in constant coefficients by the tensor unitor. -/
def Ordinary {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
    (a : ThomSumSpec.Z V O) (R : Type) [CommRing R]
    (positive : ∀ x, H V x → Prop) : Prop :=
  ∃ (t : line V O R ≅ constLine R X)
    (b : cycles R (punctured V) (twist V R O.system) V.rank)
    (u : cycles R (punctured V) (constLine R V.Total) V.rank),
    (∀ x z, positive x z → t.hom.app ⟨x⟩ (image V O R x z) = (1 : R)) ∧
    ThomIsoSpec.reduces V O R a b ∧
    (∀ s, u.val.val s = t.hom.app ⟨(vertex s 0).1⟩ (b.val.val s)) ∧
    ∀ q : ℕ, ∃ E : EulerSpec.ordinary R X q ≃ₗ[R]
        localH R (punctured V) (constLine R V.Total) (q+V.rank),
      ∀ c : cycles R (EulerSpec.base X) (constLine R X) q,
        ∃ d : cycles R (punctured V) (constLine R V.Total) (q+V.rank),
          E (Submodule.Quotient.mk c) = Submodule.Quotient.mk d ∧
          ∀ s, d.val.val s = t.hom.app ⟨(vertex s 0).1⟩
            (TensorProduct.lid R _ (ThomIsoSpec.right V O R (constLine R X)
              q c.val.val b.val.val s))

def positiveRank : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X), 0 < V.rank →
    Nonempty (Orientation V) ∧ ∀ O : Orientation V,
      ∃ (e : Lift V) (a : ThomSumSpec.Z V O),
        (∀ x, LiftCompatible V x (e x)) ∧ ThomSumSpec.Thom V O a ∧
        Ordinary V O a (ZMod 2) (fun _ z => P202Specs.LocalOrientation.IsGenerator ℤ z) ∧
        ∀ g : ∀ x, H V x, LocalChoice V g → Ordinary V O a ℤ (fun x z => z = g x)

def thomLaws : Prop :=
  ThomIsoSpec.integralType.{w} ∧ ThomIsoSpec.zeroProductType.{0,0,w} ∧
  ThomIsoSpec.restrictionType.{0,0,w} ∧ ThomIsoSpec.diskType.{w} ∧
  ThomSumSpec.coverType.{w} ∧ ThomSumSpec.sumType.{w} ∧ EulerLawsSpec.unitType.{0,w}

def eulerLaws : Prop :=
  EulerSpec.restrictionType.{w} ∧ EulerSpec.imagesType.{0,w} ∧ EulerSpec.zeroType.{0,w} ∧
  EulerLawsSpec.naturalType.{0,w} ∧ EulerLawsSpec.zeroPullType.{0,w} ∧
  EulerLawsSpec.sumType.{0,w}

def lines : Prop := Characteristic.realLineType ∧ Characteristic.complexLineType

open SmoothManifolds ModelData AtlasData TangentData TangentBundleData BundleOperationsData
  OrientationData P202Specs.SingularChains P202Specs.CompactOrientation
  BDiagonalSpec OrientationSpec TangentEulerSpec
abbrev Six := ↥(P202Specs.SpheresDisks.sphere 6)
def sphereSix : Prop :=
  ∀ (S : Manifold 6 .euclidean Six) (o : DetData.SmoothOrientation S),
    ∃ (s : SignedCharts S)
      (q : P202Specs.LocalOrientation.Orientation ℤ (P202Specs.LocalOrientation.forgetSmooth S))
      (V : VBundle ℝ Six) (O : BOrientationSpec.Orientation V) (g : ∀ x, H V x)
      (t : constLine ℤ Six ≅ O.system) (hp : 0 < V.rank),
      V.rank = 6 ∧ RepresentsSignedCharts o.val s ∧ Matches ℤ s q.val ∧
      tangent s V g ∧ LocalChoice V g ∧
      (∀ x, t.hom.app ⟨x⟩ (1 : ℤ) = O.fiber x (g x)) ∧
      ∃ (a : coc ℤ Six 6) (z : Chains ℤ (TopCat.of Six) 6)
        (u : P202Specs.LocalOrientation.SupportedGroup ℤ Six Set.univ 6),
        HEq (Submodule.Quotient.mk a : EulerSpec.ordinary ℤ Six 6)
          (EulerSpec.orientedEuler V O ℤ hp t) ∧
        DiskSpec.Represents ℤ (P202Specs.LocalOrientation.supportedPair Six Set.univ) z u ∧
        HasLocalValues ℤ q.val Set.univ u ∧
        ev (R := ℤ) a.val.val z = 2
end IndexGeometry.TOP05.OrdinaryThomSpec
