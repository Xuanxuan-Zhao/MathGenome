import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.RoughOperator
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.ExteriorCalculus
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.Cartan
import Mathlib.LinearAlgebra.ExteriorPower.BilinForm

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Curvature.FormData

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.CovectorData
open P202.ConnectionData P202.MetricData
open P202.Geometry.CurvatureAlgebra (fieldLift)
open P202.Geometry.RicciScalarBianchi (exists_orthonormal_basis)
open scoped BigOperators

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- The same smooth sections as in the de Rham complex. -/
abbrev FormValue (S : SmoothManifold n a M) (k : ℕ) :=
  Specs.Geo0702.Euler.ExteriorCalculus.smoothFormValue S k

abbrev exteriorDerivativeValue :=
  @Specs.Geo0702.Euler.ExteriorCalculus.exteriorDerivativeValue

abbrev Fiber (p : M) (k : ℕ) := _root_.SmoothManifolds.ExteriorData.Fiber (TangentSpace S p) k

/-- The evaluation of exterior elements on tangent vectors, in determinant normalization. -/
def evaluationEquiv (p : M) (k : ℕ) :
    Fiber (S := S) p k ≃ₗ[ℝ] AlternatingMap ℝ (TangentSpace S p) ℝ (Fin k) := by
  letI : FiniteDimensional ℝ (TangentSpace S p) := (_root_.SmoothManifolds.tangent_dimension S p).1
  exact LinearEquiv.ofBijective _ (_root_.SmoothManifolds.ExteriorAlgebraResults.alternating_interpretation
    (TangentSpace S p) k)

/-- The exterior-power pairing induced by the inverse tangent metric. -/
def formPairingValue (g : RiemannianMetric S) (p : M) (k : ℕ) :
    LinearMap.BilinForm ℝ (Fiber (S := S) p k) :=
  let sharp := (P202.ScalarData.musical g p).symm.toLinearMap
  LinearMap.BilinForm.exteriorPower ((pairing g p).compl₁₂ sharp sharp) k

/-- Insert the tangent vector in the first argument of the alternating form. -/
def insertValue (p : M) (k : ℕ) (v : TangentSpace S p)
    (α : Fiber (S := S) p (k + 1)) : Fiber (S := S) p k :=
  (evaluationEquiv p k).symm (AlternatingMap.curryLeft (evaluationEquiv p (k + 1) α) v)

/-- The induced derivative of an alternating form, evaluated on smooth vector fields.
The sum subtracts the derivative of each argument of the form. -/
def covariantEvaluation (L : Connection (tangentBundle S)) {k : ℕ}
    (α : FormValue S k) (X : Field S) (Y : Fin k → Field S) (p : M) : ℝ :=
  let f := fun q => evaluationEquiv q k (α.val q) (fun i => (Y i).val q)
  scalarDerivative S f p (X.val p) -
    ∑ j, evaluationEquiv p k (α.val p)
      (fun i => (Function.update Y j (L.cov X (Y j)) i).val p)

/-- The pointwise form obtained by differentiating the evaluations on a basis
of tangent vectors and extending by alternation. -/
def covariantAtValue (L : Connection (tangentBundle S)) {k : ℕ}
    (α : FormValue S k) (p : M) (v : TangentSpace S p) : Fiber (S := S) p k :=
  letI : FiniteDimensional ℝ (TangentSpace S p) := (_root_.SmoothManifolds.tangent_dimension S p).1
  letI : Module.Free ℝ (TangentSpace S p) := Module.Free.of_divisionRing ℝ (TangentSpace S p)
  let b := Module.finBasis ℝ (TangentSpace S p)
  ∑ I : _root_.SmoothManifolds.ExteriorData.Index (Module.finrank ℝ (TangentSpace S p)) k,
    covariantEvaluation L α (fieldLift p v)
      (fun i => fieldLift p (b (Set.powersetCard.ofFinEmbEquiv.symm I i))) p •
        (b.dualBasis.exteriorPower k) I

/-- In positive degree the codifferential is the negative contraction of the
induced covariant derivative. -/
def codifferentialFieldValue (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    {k : ℕ} (α : FormValue S (k + 1)) (p : M) : Fiber (S := S) p k :=
  let b := Classical.choose (exists_orthonormal_basis g p)
  Neg.neg (∑ i, insertValue p k (b i) (covariantAtValue L α p (b i)))

/-- In degree zero the codifferential has zero target. -/
def codifferentialZeroValue (_α : FormValue S 0) : PUnit.{1} := PUnit.unit

abbrev Codifferential (S : SmoothManifold n a M) :=
  ∀ k : ℕ, FormValue S (k + 1) → FormValue S k

/-- The pointwise contraction defines a smooth form. -/
def CodifferentialExists : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)), P202.LeviCivitaData.IsLeviCivita g L →
    ∀ (k : ℕ) (α : FormValue S (k + 1)),
      ∃ β : FormValue S k, β.val = codifferentialFieldValue g L α

/-- The Hodge Laplacian built from the exterior derivative and the codifferential. -/
def hodgeLaplacianWith (δ : Codifferential S) :
    ∀ k : ℕ, FormValue S k → FormValue S k
  | 0, α => δ 0 (exteriorDerivativeValue S 0 α)
  | k + 1, α => exteriorDerivativeValue S k (δ k α) +
      δ (k + 1) (exteriorDerivativeValue S (k + 1) α)

/-- The genuine smooth codifferential. Its evaluation theorem establishes
the existence of the smooth representative for every input. -/
def codifferentialValue (g : RiemannianMetric S) (L : Connection (tangentBundle S)) :
    Codifferential S := by
  classical
  exact fun k α => if h : ∃ β : FormValue S k, β.val = codifferentialFieldValue g L α then h.choose else 0

def hodgeLaplacianValue (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (_hL : P202.LeviCivitaData.IsLeviCivita g L) :
    ∀ k : ℕ, FormValue S k → FormValue S k :=
  hodgeLaplacianWith (codifferentialValue g L)

def CodifferentialEvaluation : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)), P202.LeviCivitaData.IsLeviCivita g L →
    ∀ (k : ℕ) (α : FormValue S (k + 1)),
      (codifferentialValue g L k α).val = codifferentialFieldValue g L α

/-- The genuine induced dual connection on the same cotangent fibers used
in the exterior powers. -/
def dualConnectionValue (L : Connection (tangentBundle S)) : Connection (cotangentBundle S) :=
  P202.Geometry.InducedConnections.dualConnection (tangentBundle S) (cotangentDual S) L

abbrev CovectorSection (S : SmoothManifold n a M) := Section (cotangentBundle S)

def differentialValue (f : GlobalSmooth S) : CovectorSection S :=
  ⟨dFunction S f.val ((_root_.SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property),
    _root_.SmoothManifolds.Covectors.differential_smooth S (P202.VolumeData.cotangentBundle S) f.val
      ((_root_.SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property)⟩

/-- Ricci acts on a covector by raising its index before taking the Ricci pairing. -/
def ricciActionValue (g : RiemannianMetric S) (R : P202.CurvatureData.CurvatureTensor S)
    (p : M) (α : Module.Dual ℝ (TangentSpace S p)) :
    Module.Dual ℝ (TangentSpace S p) :=
  P202.RicciData.ricci R p ((P202.ScalarData.musical g p).symm α)

abbrev scalarLaplacianValue := @P202.ScalarData.laplacian
abbrev hessianValue := @P202.ScalarData.hessian

/-- The ordinary one-form rough Laplacian specializes the bundle operator to
the dual connection. -/
def roughOneFormValue (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (α : CovectorSection S) (p : M) : Module.Dual ℝ (TangentSpace S p) :=
  Geo0702.RoughData.roughLaplacian g L (dualConnectionValue L) α p

/-- The scalar Hessian is the dual covariant derivative of the differential. -/
def HessianCovariant : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    (g : RiemannianMetric S) (L : Connection (tangentBundle S)),
    P202.LeviCivitaData.IsLeviCivita g L →
    ∀ (f : GlobalSmooth S) (X Y : Field S) (p : M),
      hessianValue g L f p (X.val p) (Y.val p) =
        ((dualConnectionValue L).cov X (differentialValue f)).val p (Y.val p)

/-- Evaluating the covariant derivative on any smooth fields gives the
tensor Leibniz formula. -/
def CovariantAtRule : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    (L : Connection (tangentBundle S)) (k : ℕ) (α : FormValue S k)
    (X : Field S) (Y : Fin k → Field S) (p : M),
    evaluationEquiv p k (covariantAtValue L α p (X.val p)) (fun i => (Y i).val p) =
      covariantEvaluation L α X Y p

/-- The fiberwise contraction has the same value in any orthonormal basis. -/
def CodifferentialOrthonormal : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (k : ℕ) (α : FormValue S (k + 1)) (p : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace S p)),
    P202.RicciData.IsOrthonormalBasis g p b →
    codifferentialFieldValue g L α p = -(∑ i, insertValue p k (b i) (covariantAtValue L α p (b i)))

/-- A one-form is identified with a smooth section of the cotangent bundle by
its linear evaluation. -/
def OneFormIdentification : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    (α : (p : M) → Fiber (S := S) p 1),
    (_root_.SmoothManifolds.ExteriorData.IsForm
      (Specs.Geo0702.Euler.ExteriorCalculus.formBundleValue S 1) α) ↔
    _root_.SmoothManifolds.SectionExtensionData.SmoothSection (cotangentBundle S)
      (fun p => (AlternatingMap.ofSubsingleton ℝ (TangentSpace S p) ℝ (0 : Fin 1)).symm
        (evaluationEquiv p 1 (α p)))

/-- In the wedge basis induced by any orthonormal tangent basis the pairing
is the Euclidean dot product. -/
def FormPairingOrthonormal : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    (g : RiemannianMetric S) (p : M) (k : ℕ)
    (b : Module.Basis (Fin n) ℝ (TangentSpace S p)),
    P202.RicciData.IsOrthonormalBasis g p b →
    ∀ I J, formPairingValue g p k (b.dualBasis.exteriorPower k I)
      (b.dualBasis.exteriorPower k J) = if I = J then 1 else 0

-- Declaration type bindings
abbrev FormType := type_of% (@FormValue)
abbrev exteriorDerivativeType := type_of% (@exteriorDerivativeValue)
abbrev formPairingType := type_of% (@formPairingValue)
abbrev insertType := type_of% (@insertValue)
abbrev covariantAtType := type_of% (@covariantAtValue)
abbrev codifferentialFieldType := type_of% (@codifferentialFieldValue)
abbrev codifferentialType := type_of% (@codifferentialValue)
abbrev codifferentialZeroType := type_of% (@codifferentialZeroValue)
abbrev hodgeLaplacianType := type_of% (@hodgeLaplacianValue)
abbrev dualConnectionType := type_of% (@dualConnectionValue)
abbrev differentialType := type_of% (@differentialValue)
abbrev ricciActionType := type_of% (@ricciActionValue)
abbrev scalarLaplacianType := type_of% (@scalarLaplacianValue)
abbrev hessianType := type_of% (@hessianValue)
abbrev roughOneFormType := type_of% (@roughOneFormValue)

end Specs.Geo0702.Curvature.FormData
