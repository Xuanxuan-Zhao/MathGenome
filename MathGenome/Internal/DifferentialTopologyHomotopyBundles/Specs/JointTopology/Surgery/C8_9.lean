import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STube
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_1

/-! TOP02-8.9. Tube systems and stratumwise control. -/
namespace JointTopology.Control
open Whitney SmoothManifolds ModelData BundleData BundleMetricData Bundle
  FiniteRegularityData Filter Topology
noncomputable section
universe u v w z t

variable {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  {P : Type t} [TopologicalSpace P]

/-- Bundle and metric may vary with the center. -/
structure StratumTube (A : Stratum S) where
  rank : ℕ
  index : Type w
  E : A.carrier → Type z
  [group : ∀ x, AddCommGroup (E x)]
  [moduleFiber : ∀ x, Module ℝ (E x)]
  [topology : TopologicalSpace (TotalSpace (Euclidean rank) E)]
  bundle : SmoothVectorBundle A.smooth rank index E
  metric : SmoothFiberMetric bundle
  tube : TubeData.Tube A.smooth S Subtype.val metric

attribute [instance] StratumTube.group StratumTube.moduleFiber StratumTube.topology

variable (D : Stratification S X ι)

def Lower (i : ι) := ∃ j, Incident X (D.piece i) (D.piece j)

abbrev System := ∀ i, Lower D i → StratumTube.{u,w,z} (D.piece i)

def inclusion (i : ι) (x : (D.piece i).carrier) : X :=
  ⟨x.val, by exact Set.mem_of_subset_of_mem (D.cover.le) (Set.mem_iUnion.mpr ⟨i,x.property⟩)⟩

def BaseMap (Q : Manifold m l P) (f : X → P) : Prop :=
  IsBoundaryless Q ∧ Continuous f ∧ ∀ i,
    IsSmooth (D.piece i).smooth Q (f ∘ inclusion D i) ∧
    MapClassData.IsSubmersion (D.piece i).smooth Q (f ∘ inclusion D i)

/-- Test the joint derivative of (π,ρ) restricted to B in every chart pair.
The representative only agrees near x, where the tube coordinates exist. -/
def PairDerivative {A B : Stratum S} (T : StratumTube.{u,w,z} A)
    (x : B.carrier) (hx : x.val ∈ T.tube.domain)
    (test : (Euclidean B.dim →L[ℝ] Euclidean A.dim × ℝ) →
      (Euclidean B.dim → Tangent B.smooth x) →
      (Euclidean A.dim → Tangent A.smooth (T.tube.pi ⟨x.val,hx⟩)) → Prop) : Prop :=
  ∀ e, ∀ ae : e ∈ B.smooth.smoothStructure.val, ∀ d, ∀ ad : d ∈ A.smooth.smoothStructure.val,
    ∀ (he : x ∈ e.source) (hd : T.tube.pi ⟨x.val,hx⟩ ∈ d.source),
    ∃ U : Set (Euclidean B.dim), IsOpen U ∧ (e x).val ∈ U ∧
    ∃ F : Euclidean B.dim → Euclidean A.dim × ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F U ∧
      (∀ᶠ y : B.carrier in 𝓝 x, ∃ h : y.val ∈ T.tube.domain,
        T.tube.pi ⟨y.val,h⟩ ∈ d.source ∧
        F (e y).val = ((d (T.tube.pi ⟨y.val,h⟩)).val, T.tube.rho ⟨y.val,h⟩)) ∧
      ∃ L, HasFDerivAt F L (e x).val ∧
        test L (tangentClass _ x e ae he) (tangentClass _ _ d ad hd)

variable (T : System.{u,v,w,z} D)

def Compatible (f : X → P) : Prop :=
  (∀ i hi j, i ≠ j → ∀ x : (D.piece j).carrier, ∀ h : x.val ∈ (T i hi).tube.domain,
    Incident X (D.piece i) (D.piece j) ∧
    PairDerivative (B := D.piece j) (T i hi) x h (fun L _ _ => Function.Surjective L)) ∧
  (∀ i hi (x : X) (h : x.val ∈ (T i hi).tube.domain),
    f x = f (inclusion D i ((T i hi).tube.pi ⟨x.val,h⟩))) ∧
  ∀ i hi j hj, Incident X (D.piece i) (D.piece j) →
    ∀ (x : X) (ha : x.val ∈ (T i hi).tube.domain) (hb : x.val ∈ (T j hj).tube.domain),
    ∀ h : ((T j hj).tube.pi ⟨x.val,hb⟩).val ∈ (T i hi).tube.domain,
      (T i hi).tube.pi ⟨_,h⟩ = (T i hi).tube.pi ⟨x.val,ha⟩ ∧
      (T i hi).tube.rho ⟨_,h⟩ = (T i hi).tube.rho ⟨x.val,ha⟩

def CompatibleTubeData (Q : Manifold m l P) (f : X → P) : Prop :=
  IsClosed X ∧ Finite ι ∧ BaseMap D Q f ∧ Compatible D T f

/-- Smooth coordinate components in each chart of the stratum. -/
def SmoothField (R : Manifold n k M) (ξ : ∀ x, Tangent R x) : Prop :=
  ∀ e, ∀ ae : e ∈ R.smoothStructure.val, ∀ x ∈ e.source,
    ∃ U : Set (Euclidean n), IsOpen U ∧ (e x).val ∈ U ∧
    ∃ V : Euclidean n → Euclidean n, ContDiffOn ℝ (⊤ : ℕ∞) V U ∧
      ∀ᶠ y in 𝓝 x, ∃ h : y ∈ e.source,
        tangentClass _ y e ae h (V (e y).val) = ξ y

abbrev Fields := ∀ (i : ι) (x : (D.piece i).carrier), Tangent (D.piece i).smooth x

def Controlled (ξ : Fields D) : Prop :=
  (∀ i, SmoothField (D.piece i).smooth (ξ i)) ∧
  ∀ i hi, ∃ U : Set M, IsOpen U ∧ (D.piece i).carrier ⊆ U ∧
    ∃ sub : U ⊆ (T i hi).tube.domain,
    ∀ j, Incident X (D.piece i) (D.piece j) →
      ∀ (x : (D.piece j).carrier) (h : x.val ∈ U),
      PairDerivative (B := D.piece j) (T i hi) x (sub h) fun L src tgt =>
        ∃ v, src v = ξ j x ∧ tgt (L v).1 = ξ i ((T i hi).tube.pi ⟨x.val,sub h⟩) ∧
          (L v).2 = 0

end
end JointTopology.Control

namespace JointTopology.ControlContracts
noncomputable section
universe u v w z t

def StratumTubeType := type_of% (@JointTopology.Control.StratumTube.{u,w,z})
def StratumTubeValue : StratumTubeType.{u,w,z} := @JointTopology.Control.StratumTube.{u,w,z}

def LowerType := type_of% (@JointTopology.Control.Lower.{u,v})
def LowerValue : LowerType.{u,v} := @JointTopology.Control.Lower.{u,v}

def SystemType := type_of% (@JointTopology.Control.System.{u,v,w,z})
def SystemValue : SystemType.{u,v,w,z} := @JointTopology.Control.System.{u,v,w,z}

def inclusionType := type_of% (@JointTopology.Control.inclusion.{u,v})
def inclusionValue : inclusionType.{u,v} := @JointTopology.Control.inclusion.{u,v}

def BaseMapType := type_of% (@JointTopology.Control.BaseMap.{u,v,t})
def BaseMapValue : BaseMapType.{u,v,t} := @JointTopology.Control.BaseMap.{u,v,t}

def PairDerivativeType := type_of% (@JointTopology.Control.PairDerivative.{u,w,z})
def PairDerivativeValue : PairDerivativeType.{u,w,z} := @JointTopology.Control.PairDerivative.{u,w,z}

def CompatibleType := type_of% (@JointTopology.Control.Compatible.{u,v,w,z,t})
def CompatibleValue : CompatibleType.{u,v,w,z,t} := @JointTopology.Control.Compatible.{u,v,w,z,t}

def CompatibleTubeDataType := type_of% (@JointTopology.Control.CompatibleTubeData.{u,v,w,z,t})
def CompatibleTubeDataValue : CompatibleTubeDataType.{u,v,w,z,t} := @JointTopology.Control.CompatibleTubeData.{u,v,w,z,t}

def SmoothFieldType := type_of% (@JointTopology.Control.SmoothField.{u})
def SmoothFieldValue : SmoothFieldType.{u} := @JointTopology.Control.SmoothField.{u}

def FieldsType := type_of% (@JointTopology.Control.Fields.{u,v})
def FieldsValue : FieldsType.{u,v} := @JointTopology.Control.Fields.{u,v}

def ControlledType := type_of% (@JointTopology.Control.Controlled.{u,v,w,z})
def ControlledValue : ControlledType.{u,v,w,z} := @JointTopology.Control.Controlled.{u,v,w,z}

end
end JointTopology.ControlContracts
