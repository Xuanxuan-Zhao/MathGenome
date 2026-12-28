import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalData
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HReplacements

noncomputable section
universe u
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
open P202Specs.UniversalCoefficientsCohomology
namespace JointTopology.Homotopy.HEMMap.Spec
open HUniversal.Spec HLocalData.Spec HReplacements.Spec

variable {A D X Y : Type u} [AddCommGroup A] [AddCommGroup D]
  [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y] {s : ℕ}

def Label (l : A →ₗ[ℤ] D) (M : Model A s X) (N : Model D s Y)
    (f : PointedMap X Y M.point N.point) : Prop :=
  ∀ a, (N.label (HPi.Spec.induced s f a)).toAdd = l (M.label a).toAdd

def maps : Prop :=
  ∃ h : Hure.{u}, normalized h ∧
  ∀ (A D : Type u) [AddCommGroup A] [AddCommGroup D] (l : A →ₗ[ℤ] D)
    (s : ℕ) (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (M : Model A s X) (N : Model D s Y),
    ∃ (f : PointedMap X Y M.point N.point) (c : cohom A s M.point) (d : cohom D s N.point),
      realizes h M c ∧ realizes h N d ∧ C3_6.Spec.represents d ∧
      C3_6.Spec.pull f d =
        homologyMap (coefficientMap ℤ A D (red M.point) l) ((s+1 : ℕ) : ℤ) c ∧
      Label l M N f

def Acyclic (B : Type) [CommRing B] (W : Type u) [TopologicalSpace W] : Prop :=
  ∀ n : ℤ, Subsingleton ((Chains.reducedSingularHomologyFunctor_value B B n).obj (TopCat.of W))

def FiberType (T : Type u) [AddCommGroup T] (s : ℕ) {x : X} {y : Y}
    (f : PointedMap X Y x y) (W : Type u) [TopologicalSpace W] [CWStructure W] : Prop :=
  ∃ (K : Model T s W) (z : hofib f.map y) (a : PointedMap W (hofib f.map y) K.point z),
    cwApproximation a

def factor : Prop :=
  ∀ (A D : Type u) [AddCommGroup A] [AddCommGroup D] (l : A →ₗ[ℤ] D)
    (r : ℕ) (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (M : Model A (r+1) X) (N : Model D (r+1) Y),
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CWStructure Z)
      (I : Model (LinearMap.range l) (r+1) Z)
      (f : PointedMap X Z M.point I.point) (g : PointedMap Z Y I.point N.point)
      (W V : Type u) (_ : TopologicalSpace W) (_ : TopologicalSpace V)
      (_ : CWStructure W) (_ : CWStructure V),
      Label l.rangeRestrict M I f ∧ Label (LinearMap.range l).subtype I N g ∧
      Label l M N (g.comp f) ∧ FiberType (LinearMap.ker l) (r+1) f W ∧
      FiberType (D ⧸ LinearMap.range l) r g V ∧
      ∀ (B : Type) [CommRing B], Acyclic B W → Acyclic B V →
        homologyEquivalence B (g.comp f)
end JointTopology.Homotopy.HEMMap.Spec
