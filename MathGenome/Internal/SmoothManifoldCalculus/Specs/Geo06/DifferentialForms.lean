import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorAlgebra
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleOperations
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch07.ExteriorDerivative

/-! Ordinary differential forms on the intrinsic tangent fibers (GEO-06 C04.01). -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.DifferentialForms

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.CovectorData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.ExteriorDerivativeData Module Set

universe u

/-- Coefficients after applying the exterior power of a linear map on coframe
coordinates. The target index selects rows and the source index selects columns. -/
def minorTransport {m n : ℕ} (k : ℕ) (A : Euclidean m →ₗ[ℝ] Euclidean n)
    (f : Index m k → ℝ) (I : Index n k) : ℝ :=
  ∑ J : Index m k, f J * (Matrix.of (fun i j : Fin k =>
    A (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm J j) 1)
      (Set.powersetCard.ofFinEmbEquiv.symm I i))).det

def exteriorMap_coefficientsType : Prop :=
  ∀ {m n : ℕ} (k : ℕ) (A : Euclidean m →ₗ[ℝ] Euclidean n) (x : ⋀[ℝ]^k (Euclidean m))
    (I : Index n k),
    ((Pi.basisFun ℝ (Fin n)).exteriorPower k).repr (exteriorPower.map k A x) I =
      minorTransport k A (((Pi.basisFun ℝ (Fin m)).exteriorPower k).equivFun x) I

section Manifold
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- The section considered as a map to the exterior bundle total space. -/
def sectionMap {k : ℕ} (ω : Field S k) (p : M) :
    Bundle.TotalSpace (Euclidean (n.choose k)) (fun q => Fiber (TangentSpace S q) k) :=
  ⟨p, ω p⟩

/-- The coordinate coframe, dual to the full intrinsic tangent coordinates. -/
def coordinateCoframe (C : CotangentBundle S) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (p : c.source) :
    Basis (Fin n) ℝ (CotangentFiber S p.val) :=
  ((Pi.basisFun ℝ (Fin n)).map
    (C.tangent.fiberCoordinates.equiv c hc p.val p.property).symm).dualBasis

/-- The support is closed in the base manifold. -/
def supportValue {k : ℕ} (ω : Field S k) : Set M := sectionSupport ω

def scalarEquivValue (S : SmoothManifold n a M) : Field S 0 ≃ₗ[ℝ] (M → ℝ) :=
  LinearEquiv.piCongrRight (fun p => exteriorPower.zeroEquiv ℝ (CotangentFiber S p))

end Manifold

abbrev supportType := type_of% @supportValue
abbrev scalarEquivType := type_of% @scalarEquivValue

def exists_formBundlesType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M),
    ∃ (C : CotangentBundle S) (B : ∀ k, FormBundle C k),
      letI := (cotangentSpace C).topology
      ∀ k, (B k).modelEquiv = Specs.Geo06.SmoothBundleOperations.exteriorModelCoordinates n k

def exists_formBundleType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (k : ℕ),
    ∃ B : FormBundle C k,
      letI := (cotangentSpace C).topology
      B.modelEquiv = Specs.Geo06.SmoothBundleOperations.exteriorModelCoordinates n k

abbrev coefficient_expansionType :=
  Specs.SmoothManifolds.Ch07.ExteriorAlgebra.coefficient_expansionType.{u}

def coefficients_evaluateType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (k : ℕ) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (ω : Field S k) (p : c.source) (I : Index n k),
    coefficients C k c hc ω p I = evaluate (TangentSpace S p.val) k (ω p.val)
      (fun j => (C.tangent.fiberCoordinates.equiv c hc p.val p.property).symm
        (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1))

def bundle_coordinatesType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (k : ℕ) (B : FormBundle C k),
    letI := (cotangentSpace C).topology
    B.modelEquiv = Specs.Geo06.SmoothBundleOperations.exteriorModelCoordinates n k →
    ∀ (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (ω : Field S k)
      (p : c.source) (I : Index n k),
    letI := (cotangentSpace C).topology
    letI := B.space.topology
    ((B.space.bundle.trivialization ⟨c, hc⟩) (sectionMap ω p.val)).2
      (Specs.Geo06.SmoothBundleOperations.exteriorIndex n k I) = coefficients C k c hc ω p I

/-- The actual cotangent coframe change, in increasing exterior coordinates. -/
def change_coefficientsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (k : ℕ) (c d : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (ω : Field S k) (p : M) (hp : p ∈ c.source) (hq : p ∈ d.source) (I : Index n k),
    let A := ((coordinateCoframe C c hc ⟨p, hp⟩).equivFun.symm.trans
      (coordinateCoframe C d hd ⟨p, hq⟩).equivFun).toLinearMap
    coefficients C k d hd ω ⟨p, hq⟩ I =
      minorTransport k A (coefficients C k c hc ω ⟨p, hp⟩) I

def smooth_iff_regularType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (k : ℕ) (B : FormBundle C k)
    (ω : Field S k), IsForm B ω ↔ IsRegularField C ⊤ k ω

def continuous_iff_sectionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (k : ℕ) (B : FormBundle C k)
    (ω : Field S k), IsContinuousField C k ω ↔
      letI := (cotangentSpace C).topology
      letI := B.space.topology
      Continuous (sectionMap ω)

def regular_iff_continuousType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (k : ℕ) (ω : Field S k),
    IsRegularField C 0 k ω ↔ IsContinuousField C k ω

/-- Optional regularity on the same intrinsic fields, including order 1. -/
def RegularForm {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (r : ℕ∞) (k : ℕ) :=
  {ω : Field S k // IsRegularField C r k ω}

def ContinuousForm {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (k : ℕ) :=
  {ω : Field S k // IsContinuousField C k ω}

def wedge_regularType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (r : ℕ∞) (k l : ℕ)
    (α : Field S k) (β : Field S l), IsRegularField C r k α → IsRegularField C r l β →
      IsRegularField C r (k+l) (fieldWedge α β)

def wedge_continuousType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (k l : ℕ)
    (α : Field S k) (β : Field S l), IsContinuousField C k α → IsContinuousField C l β →
      IsContinuousField C (k+l) (fieldWedge α β)

abbrev wedge_smoothType := Specs.SmoothManifolds.Ch07.ExteriorAlgebra.wedge_smoothType.{u}

def scalar_regularType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (r : ℕ∞) (ω : Field S 0),
    IsRegularField C r 0 ω ↔
      _root_.SmoothManifolds.PartitionData.ScalarContDiff r S.smoothStructure.val (scalarEquivValue S ω)

def scalar_continuousType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (ω : Field S 0),
    IsContinuousField C 0 ω ↔ Continuous (scalarEquivValue S ω)

def scalar_smoothType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (B : FormBundle C 0)
    (ω : Field S 0),
    IsForm B ω ↔ _root_.SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val (scalarEquivValue S ω)

end Specs.Geo06.DifferentialForms
