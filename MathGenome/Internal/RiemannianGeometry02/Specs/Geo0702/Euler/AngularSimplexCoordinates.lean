import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularPeriod

/-! Smooth simplices and the angular coefficient in positive orthonormal fibre coordinates. -/

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Euler.AngularSimplexCoordinates

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.MapClassData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleOperationsData
open _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.IntegrationCochainData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open _root_.SmoothManifolds.SmoothSingularData _root_.SmoothManifolds.SimplexPullbackIntegral
open _root_.SmoothManifolds.ClassicalData (volume)
open _root_.Geo0702.FrameData (BundleOrientation)
open AngularForm (UnitFibre fibreTopology fibreInclusion nonzeroSet unitCoordinate
  sphericalArea angularCoefficient)
open AngularPeriod (angularDomain fibreVector IsPositiveOrthonormalBasis)
open ExteriorCalculus
open P202.ConnectionData (scalarDerivative)
open Bundle Set
open scoped Matrix

universe u v

/-- The derivative of a smooth scalar coordinate along a smooth closed simplex
agrees with that of any smooth ambient extension of its composite. -/
def scalarDerivativeSimplexType : Prop :=
  ∀ {n q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (σ : SingularSimplex S q)
    (g : M → ℝ) (hg : SmoothOnBase S g univ)
    (G : Euclidean q → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (h : ∀ x, g (σ.val x) = G x.val) (x : Simplex q) (v : Euclidean q),
    scalarDerivative S g (σ.val x) (simplexDifferential S (cotangentValue S) σ x v) =
      fderiv ℝ G x.val v

/-- A smooth ambient parametrization of unit vectors on the simplex gives a
smooth simplex in the embedded unit fibre with its original topology. -/
def normalizedSimplexType : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    {q : ℕ} (hm : 0 < m) (g : SmoothFiberMetric B)
    (o : BundleOrientation B) (p : M) (e : Module.Basis (Fin (2*m)) ℝ (E p)),
    IsPositiveOrthonormalBasis g o p e →
    ∀ hU : IsOpen (nonzeroSet (2*m) E),
      letI : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
      ∀ (Q : SmoothManifold (2*m-1) .euclidean (UnitFibre g p)),
        IsSmoothEmbedding Q (angularDomain B hU) (fibreInclusion g p) →
        ∀ (F : Euclidean q → Euclidean ((2*m-1)+1)),
          ContDiff ℝ (⊤ : ℕ∞) F →
          (∀ x : Simplex q, F x.val ⬝ᵥ F x.val = 1) →
          ∃ σ : SingularSimplex Q q, ∀ x, (σ.val x).val = fibreVector e (F x.val) hm

/-- The angular pullback evaluated on any ordered tuple is the outward-first
determinant of the unit vector and the derivatives of its ambient coordinates. -/
def normalizedSimplexCoefficientType : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    {q : ℕ} (hm : 0 < m) (g : SmoothFiberMetric B)
    (p : M) (e : Module.Basis (Fin (2*m)) ℝ (E p))
    (hU : IsOpen (nonzeroSet (2*m) E)),
      letI : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
      ∀ (Q : SmoothManifold (2*m-1) .euclidean (UnitFibre g p))
        (hi : IsSmoothMap Q (angularDomain B hU) (fibreInclusion g p))
        (Ψ : smoothFormValue (angularDomain B hU) (2*m-1)),
        (∀ i, SmoothOnBase Q (unitCoordinate e i) univ) →
        (∀ (x : UnitFibre g p) (V : Fin (2*m-1) → TangentSpace Q x),
          evaluate (TangentSpace Q x) (2*m-1)
            ((pullbackValue (fibreInclusion g p) hi (2*m-1) Ψ).val x) V =
            angularCoefficient m * sphericalArea hm Q e x V) →
        ∀ (σ : SingularSimplex Q q) (F : Euclidean q → Euclidean ((2*m-1)+1)),
          ContDiff ℝ (⊤ : ℕ∞) F →
          (∀ x, (σ.val x).val = fibreVector e (F x.val) hm) →
          ∀ (x : Simplex q) (V : Fin (2*m-1) → Euclidean q),
            simplexPullback (C := cotangentValue Q)
              (pullbackValue (fibreInclusion g p) hi (2*m-1) Ψ).val σ x V =
                angularCoefficient m *
                  volume ((2*m-1)+1) (Fin.cons (F x.val) (fun k => fderiv ℝ F x.val (V k)))

end Specs.Geo0702.Euler.AngularSimplexCoordinates
