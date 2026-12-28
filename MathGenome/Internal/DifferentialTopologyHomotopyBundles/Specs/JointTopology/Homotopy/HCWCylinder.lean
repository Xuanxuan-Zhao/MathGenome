import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCWGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCWQuotient
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellularApproximation

noncomputable section
open P202.Cellular Set Topology
universe u
namespace JointTopology.Homotopy.HCWCylinder
open HCG HCG.Spec HReplacements.Spec HCWQuotient HCWGlueSpec

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def Part [CWStructure Y] (i : X → Y) : Prop :=
  IsClosedEmbedding i ∧ ∃ A : Subcomplex Y, A.carrier = range i

def EndMap [CWStructure X] [CWStructure Y] (i : X → Y) : Prop :=
  ∃ h : Continuous i, SubcomplexMap (⟨i,h⟩ : C(X,Y))

def Spec.ordinary : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    (f : C(X,Y)), IsCellular f →
    ∃ _ : CWStructure (cylinder f), EndMap (cylinderIn f) ∧ EndMap (cylinderTarget f) ∧
      ∀ x ∈ skeleton X 0, ∃ A : Subcomplex (cylinder f),
        A.carrier = range (fun t : Interval => cylinderPoint f (forgetK.symm (x,t)))

def Spec.reduced : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    {x : X} {y : Y} (f : basedMap x y), IsCellular f.val → x ∈ skeleton X 0 →
    ∃ _ : CWStructure (reducedCylinder f), EndMap (reducedIn f) ∧ EndMap (reducedTarget f)

def Spec.cone : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (x : X), x ∈ skeleton X 0 →
    ∃ _ : CWStructure (reducedCone x), EndMap (coneBase x)

def Spec.mapping : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    {x : X} {y : Y} (f : basedMap x y), IsCellular f.val → x ∈ skeleton X 0 →
    ∃ _ : CWStructure (mappingCone f), EndMap (mappingConeTarget f) ∧
      (Part f.val → Part (mappingConeCone f))

def Spec.iterated : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    {x : X} {y : Y} (f : basedMap x y), IsCellular f.val → x ∈ skeleton X 0 →
    ∃ (_ : CWStructure (mappingCone f)) (j : basedMap y (mappingConeTarget f y)),
      j.val.toFun = mappingConeTarget f ∧ SubcomplexMap j.val ∧
      ∃ (_ : CWStructure (mappingCone j)) (A : Subcomplex (mappingCone j)) (a : A),
        EndMap (mappingConeTarget j) ∧ IsClosedEmbedding (mappingConeCone j) ∧
        A.carrier = range (mappingConeCone j) ∧
        Presents A.carrier (proj A.carrier) ∧ Model A a (proj A.carrier)

end JointTopology.Homotopy.HCWCylinder
