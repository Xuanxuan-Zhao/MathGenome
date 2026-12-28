import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.BundleOperations
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.BundleMetrics

/-! Smooth real bundles for TOP-02 and TOP-06. The P104 constructions specify
the actual fibers, domains and induced coordinates of the operations.
Existence and comparison results are separate from these definitions. -/
namespace JointTopology.BundleDefs
open SmoothManifolds ModelData AtlasData BundleData BundleOperationsData
  TangentData TangentBundleData
noncomputable section
universe u v w z t l

abbrev VectorBundle := @BundleData.SmoothVectorBundle.{u,v,w}
abbrev Pullback := @BundleOperationsData.PullbackBundle.{u,v,w,t}
abbrev WhitneySum := @BundleOperationsData.DirectSumBundle.{u,v,w,z,t}
abbrev Dual := @BundleOperationsData.DualBundle.{u,v,w}
abbrev Tensor := @BundleOperationsData.TensorBundle.{u,v,w,z,t}
abbrev ExteriorPower := @BundleOperationsData.ExteriorBundle.{u,v,w}
abbrev Subbundle := @QuotientData.SmoothSubbundle.{u,v,w}
abbrev QuotientBundle := @QuotientData.SmoothQuotient.{u,v,w,z,t}
abbrev FiberMetric := @BundleMetricData.SmoothFiberMetric.{u,v,w}
abbrev TangentBundle := @BundleOperationsData.TangentRealization.{u}
abbrev Cotangent := @BundleOperationsData.CotangentBundle.{u}

variable {m n r s : ℕ} {a b : ModelKind}
  {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N}

section Sections
variable {ι : Type w} {E : M → Type z}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E)

/-- Smoothness on each frame domain, including ambient extensions at the face. -/
abbrev IsSmoothSection (σ : ∀ x, E x) : Prop :=
  ∀ i, SmoothOnBase S (fun x => (B.trivialization i ⟨x, σ x⟩).2) (B.baseSet i)

abbrev SmoothSection := {σ : ∀ x, E x // IsSmoothSection B σ}

abbrev IsSectionAlong (A : Manifold n b N) (f : N → M) (σ : ∀ y, E (f y)) : Prop :=
  IsSmooth A S f ∧ ∀ i, SmoothOnBase A
    (fun y => (B.trivialization i ⟨f y, σ y⟩).2) (f ⁻¹' B.baseSet i)

/-- Each column in the two frames is a smooth vector on the overlap. -/
abbrev IsMorphismOver {κ : Type t} {F : N → Type l}
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean s) F)]
    (D : SmoothVectorBundle T s κ F) (f : M → N) (L : ∀ x, E x →ₗ[ℝ] F (f x)) : Prop :=
  IsSmooth S T f ∧ ∀ i j (k : Fin r), SmoothOnBase S
    (fun x => (D.trivialization j ⟨f x, L x ((B.trivialization i).symm x (Pi.single k 1))⟩).2)
    (B.baseSet i ∩ f ⁻¹' D.baseSet j)

variable {κ : Type t} {F : M → Type l}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean s) F)]
  (D : SmoothVectorBundle S s κ F)

abbrev IsMorphism (L : ∀ x, E x →ₗ[ℝ] F x) : Prop :=
  ∀ i j (k : Fin r), SmoothOnBase S
    (fun x => (D.trivialization j ⟨x, L x ((B.trivialization i).symm x (Pi.single k 1))⟩).2)
    (B.baseSet i ∩ D.baseSet j)

abbrev Morphism := {L : ∀ x, E x →ₗ[ℝ] F x // IsMorphism B D L}

abbrev Isomorphism :=
  {L : ∀ x, E x ≃ₗ[ℝ] F x //
    IsMorphism B D (fun x => (L x).toLinearMap) ∧
    IsMorphism D B (fun x => (L x).symm.toLinearMap)}

end Sections

section Tangent
variable {TB : TangentBundleStructure S} (R : TangentRealization TB)

abbrev RiemannianMetric :=
  letI := R.space.topology
  FiberMetric R.space.bundle

abbrev IsVectorField (X : ∀ x, TangentSpace S x) : Prop :=
  letI := R.space.topology
  IsSmoothSection R.space.bundle X

abbrev IsFieldAlong (A : Manifold n b N) (f : N → M)
    (X : ∀ y, TangentSpace S (f y)) : Prop :=
  letI := R.space.topology
  IsSectionAlong R.space.bundle A f X

/-- Joint extensions with real time, or time restricted to a subset such as I. -/
abbrev IsTimeField {J : Type v} [TopologicalSpace J] (time : J → ℝ)
    (X : J → ∀ x, TangentSpace S x) : Prop :=
  letI := R.space.topology
  ∀ p : J × M, ∀ c ∈ S.smoothStructure.val, p.2 ∈ c.source →
    ∀ i, p.2 ∈ R.space.bundle.baseSet i →
      JointExtension (fun q : J × M => (time q.1, (c q.2).val))
        (fun q => (R.space.bundle.trivialization i ⟨q.2, X q.1 q.2⟩).2) p

abbrev TimeDependentField :=
  {X : ℝ → ∀ x, TangentSpace S x // IsTimeField R id X}

abbrev IsFieldAlongPathFamily (A : Manifold n b N) (H : unitInterval × N → M)
    (X : ∀ q, TangentSpace S (H q)) : Prop :=
  letI := R.space.topology
  IsSmoothPathFamily A S H ∧
    ∀ p, ∀ c ∈ A.smoothStructure.val, p.2 ∈ c.source →
      ∀ i, H p ∈ R.space.bundle.baseSet i →
        JointExtension (fun q : unitInterval × N => (q.1.val, (c q.2).val))
          (fun q => (R.space.bundle.trivialization i ⟨H q, X q⟩).2) p

end Tangent

/- P104 uses derivation fibers here. Its normal data includes the germ
differential, smooth image and smooth quotient. The embedding hypothesis
belongs to the embedding construction theorem. The data also apply to
immersions with multiple sheets, indexed by points of the source. -/
abbrev NormalBundle := @BundleOperationsData.NormalBundle.{u}

variable {P : Type u} [TopologicalSpace P] {A : Manifold n b P} {f : M → P}

abbrev NormalFiber (B : NormalBundle S A f) (x : M) :=
  QuotientData.QuotientFiber (E := fun p => TangentSpace A (f p))
    (fun p => LinearMap.range (B.differential p)) x

abbrev NormalSection (B : NormalBundle S A f) :=
  letI := B.ambientRealization.space.topology
  letI := B.pullback.space.topology
  letI := B.quotient.topology
  SmoothSection B.quotient.bundle

end
end JointTopology.BundleDefs

namespace JointTopology.BundleContracts
noncomputable section
universe u v w z t l

def VectorBundleType := type_of% (@BundleDefs.VectorBundle.{u,v,w})
def VectorBundleValue : VectorBundleType.{u,v,w} := @BundleDefs.VectorBundle.{u,v,w}

def PullbackType := type_of% (@BundleDefs.Pullback.{u,v,w,z})
def PullbackValue : PullbackType.{u,v,w,z} := @BundleDefs.Pullback.{u,v,w,z}

def WhitneySumType := type_of% (@BundleDefs.WhitneySum.{u,v,w,z,t})
def WhitneySumValue : WhitneySumType.{u,v,w,z,t} := @BundleDefs.WhitneySum.{u,v,w,z,t}

def DualType := type_of% (@BundleDefs.Dual.{u,v,w})
def DualValue : DualType.{u,v,w} := @BundleDefs.Dual.{u,v,w}

def TensorType := type_of% (@BundleDefs.Tensor.{u,v,w,z,t})
def TensorValue : TensorType.{u,v,w,z,t} := @BundleDefs.Tensor.{u,v,w,z,t}

def ExteriorPowerType := type_of% (@BundleDefs.ExteriorPower.{u,v,w})
def ExteriorPowerValue : ExteriorPowerType.{u,v,w} := @BundleDefs.ExteriorPower.{u,v,w}

def SubbundleType := type_of% (@BundleDefs.Subbundle.{u,v,w})
def SubbundleValue : SubbundleType.{u,v,w} := @BundleDefs.Subbundle.{u,v,w}

/-- Preserve the two universe parameters of the quotient descent property. -/
private def signatureOf {α : Sort u} (_ : α) := α
def QuotientBundleType := signatureOf (@BundleDefs.QuotientBundle.{u,v,w,z,t})
def QuotientBundleValue : QuotientBundleType.{u,v,w,z,t} := @BundleDefs.QuotientBundle.{u,v,w,z,t}

def FiberMetricType := type_of% (@BundleDefs.FiberMetric.{u,v,w})
def FiberMetricValue : FiberMetricType.{u,v,w} := @BundleDefs.FiberMetric.{u,v,w}

def TangentBundleType := type_of% (@BundleDefs.TangentBundle.{u})
def TangentBundleValue : TangentBundleType.{u} := @BundleDefs.TangentBundle.{u}

def CotangentType := type_of% (@BundleDefs.Cotangent.{u})
def CotangentValue : CotangentType.{u} := @BundleDefs.Cotangent.{u}

def IsSmoothSectionType := type_of% (@BundleDefs.IsSmoothSection.{u,v,w})
def IsSmoothSectionValue : IsSmoothSectionType.{u,v,w} := @BundleDefs.IsSmoothSection.{u,v,w}

def SmoothSectionType := type_of% (@BundleDefs.SmoothSection.{u,v,w})
def SmoothSectionValue : SmoothSectionType.{u,v,w} := @BundleDefs.SmoothSection.{u,v,w}

def IsSectionAlongType := type_of% (@BundleDefs.IsSectionAlong.{u,v,w,z})
def IsSectionAlongValue : IsSectionAlongType.{u,v,w,z} := @BundleDefs.IsSectionAlong.{u,v,w,z}

def IsMorphismOverType := type_of% (@BundleDefs.IsMorphismOver.{u,v,w,z,t,l})
def IsMorphismOverValue : IsMorphismOverType.{u,v,w,z,t,l} := @BundleDefs.IsMorphismOver.{u,v,w,z,t,l}

def IsMorphismType := type_of% (@BundleDefs.IsMorphism.{u,v,w,z,t})
def IsMorphismValue : IsMorphismType.{u,v,w,z,t} := @BundleDefs.IsMorphism.{u,v,w,z,t}

def MorphismType := type_of% (@BundleDefs.Morphism.{u,v,w,z,t})
def MorphismValue : MorphismType.{u,v,w,z,t} := @BundleDefs.Morphism.{u,v,w,z,t}

def IsomorphismType := type_of% (@BundleDefs.Isomorphism.{u,v,w,z,t})
def IsomorphismValue : IsomorphismType.{u,v,w,z,t} := @BundleDefs.Isomorphism.{u,v,w,z,t}

def RiemannianMetricType := type_of% (@BundleDefs.RiemannianMetric.{u})
def RiemannianMetricValue : RiemannianMetricType.{u} := @BundleDefs.RiemannianMetric.{u}

def IsVectorFieldType := type_of% (@BundleDefs.IsVectorField.{u})
def IsVectorFieldValue : IsVectorFieldType.{u} := @BundleDefs.IsVectorField.{u}

def IsFieldAlongType := type_of% (@BundleDefs.IsFieldAlong.{u,v})
def IsFieldAlongValue : IsFieldAlongType.{u,v} := @BundleDefs.IsFieldAlong.{u,v}

def IsTimeFieldType := type_of% (@BundleDefs.IsTimeField.{u,v})
def IsTimeFieldValue : IsTimeFieldType.{u,v} := @BundleDefs.IsTimeField.{u,v}

def TimeDependentFieldType := type_of% (@BundleDefs.TimeDependentField.{u})
def TimeDependentFieldValue : TimeDependentFieldType.{u} := @BundleDefs.TimeDependentField.{u}

def IsFieldAlongPathFamilyType := type_of% (@BundleDefs.IsFieldAlongPathFamily.{u,v})
def IsFieldAlongPathFamilyValue : IsFieldAlongPathFamilyType.{u,v} := @BundleDefs.IsFieldAlongPathFamily.{u,v}

def NormalBundleType := type_of% (@BundleDefs.NormalBundle.{u})
def NormalBundleValue : NormalBundleType.{u} := @BundleDefs.NormalBundle.{u}

def NormalFiberType := type_of% (@BundleDefs.NormalFiber.{u})
def NormalFiberValue : NormalFiberType.{u} := @BundleDefs.NormalFiber.{u}

def NormalSectionType := type_of% (@BundleDefs.NormalSection.{u})
def NormalSectionValue : NormalSectionType.{u} := @BundleDefs.NormalSection.{u}

end
end JointTopology.BundleContracts
