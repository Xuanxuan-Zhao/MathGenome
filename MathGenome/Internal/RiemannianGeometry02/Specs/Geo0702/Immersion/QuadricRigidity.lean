import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.AugmentedConnection
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.QuadricDerivative

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Immersion.QuadricRigidity

open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
open _root_.SmoothManifolds.ModelData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.SpaceFormData
open P202.HyperboloidData
open Specs.Geo0702.Core.Models
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.FundamentalData (SumBundle sumPairingValue)
open Specs.Geo0702.Immersion.AugmentedConnection (AugmentedBundle pairingValue)

universe v w
variable {n k : ℕ} {M : Type} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) F)]
  {B : SmoothVectorBundle S k ι F} {g : RiemannianMetric S} {N : NormalData B}
  {H : Type} [AddCommGroup H] [Module ℝ H]
  {Q : Set H} [TopologicalSpace H]
  {T : SmoothManifold (n + k) .euclidean Q} {h : RiemannianMetric T}

/-- The tangent, normal and radial contributions in the actual flat ambient vector space. -/
def ambientFrame (J : (y : Q) → TangentSpace T y →ₗ[ℝ] H)
    (R : Realization g h N) (p : M) (z : (TangentSpace S p × F p) × ℝ) : H :=
  letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  J (R.map p) (R.immersion.differential p z.1.1 + (R.normalIso.equiv p z.1.2).val) +
    z.2 • (R.map p).val

/-- Global parallel metric coordinates, expressed by smooth scalar components
and intertwining the covariant derivative with ordinary differentiation. -/
def ParallelFrame (V : SumBundle B) (W : letI := V.space.topology; AugmentedBundle V.space.bundle)
    (Dhat : letI := V.space.topology; letI := W.line.space.topology
      letI := W.sum.space.topology; Connection W.sum.space.bundle)
    (c : ℝ) (q : H → H → ℝ)
    (f : (p : M) → ((TangentSpace S p × F p) × ℝ) → H) : Prop :=
  letI := V.space.topology
  letI := W.line.space.topology
  letI := W.sum.space.topology
  (∀ p, ∃ L : ((TangentSpace S p × F p) × ℝ) ≃ₗ[ℝ] H, ⇑L = f p) ∧
  (∀ p x y, q (f p x) (f p y) = pairingValue (sumPairingValue g N p) c x y) ∧
  ∀ (t : Section W.sum.space.bundle) (ℓ : H →ₗ[ℝ] ℝ),
    ∃ s : GlobalSmooth S, (∀ p, s.val p = ℓ (f p (t.val p))) ∧
      ∀ (X : Field S) (p : M), (act S X s).val p = ℓ (f p ((Dhat.cov X t).val p))

def ParallelFor (c : ℝ) (q : H → H → ℝ)
    (J : (y : Q) → TangentSpace T y →ₗ[ℝ] H) (R : Realization g h N) : Prop :=
  ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (V : SumBundle B), letI := V.space.topology
    ∀ (D : Connection V.space.bundle),
    FundamentalData.connectionFormulaValue g C N V D →
    ∀ (W : AugmentedBundle V.space.bundle),
    letI := W.line.space.topology
    letI := W.sum.space.topology
    ∀ (Dhat : Connection W.sum.space.bundle),
      AugmentedConnection.adaptedFormulaValue V g N W D c Dhat →
      ParallelFrame (g := g) (N := N) V W Dhat c q (ambientFrame J R)

def RigidityFor (q : H → H → ℝ)
    (J : (y : Q) → TangentSpace T y →ₗ[ℝ] H) (R₁ R₂ : Realization g h N) : Prop :=
  ∃ A : H ≃ₗ[ℝ] H,
    (∀ x y, q (A x) (A y) = q x y) ∧
    (∀ z, A z ∈ Q ↔ z ∈ Q) ∧
    (IsEmpty M → A = LinearEquiv.refl ℝ H) ∧
    (∀ p z, A (ambientFrame J R₁ p z) = ambientFrame J R₂ p z) ∧
    ∃ I : _root_.SmoothManifolds.MapData.Diffeomorph T.smoothStructure.val T.smoothStructure.val,
      Specs.Geo0702.Core.Metric.isometryValue h h I ∧
      (∀ y, (I.toEquiv y).val = A y.val) ∧
      ∃ e : ∀ p, I.toEquiv (R₁.map p) = R₂.map p,
        letI := (normalSpace R₁.immersion R₁.geometry.ambientMetric R₁.geometry.splitting).topology
        letI := (normalSpace R₂.immersion R₂.geometry.ambientMetric R₂.geometry.splitting).topology
        ∀ p ξ, cast (congrArg (TangentSpace T) (e p))
          (differential T T I.toEquiv I.contDiff_toFun (R₁.map p)
            (R₁.normalIso.equiv p ξ).val) = (R₂.normalIso.equiv p ξ).val

def SphericalParallel : Prop :=
  ∀ {n k : ℕ} {c : ℝ}, 2 ≤ n + k → 0 < c →
    ∀ {A : EuclideanModel (n + k + 1)} (P : SphericalModel (n + k) (radiusValue c) A)
    {M : Type} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) F)]
    {B : SmoothVectorBundle S k ι F} {g : RiemannianMetric S} {N : NormalData B}
    (R : Realization g P.metric N),
      ParallelFor c (inner ℝ) (sphericalDifferentialValue P) R

def HyperbolicParallel : Prop :=
  ∀ {n k : ℕ} {c : ℝ}, 2 ≤ n + k → c < 0 →
    ∀ (P : HyperboloidModel (n + k) (radiusValue c))
    {M : Type} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) F)]
    {B : SmoothVectorBundle S k ι F} {g : RiemannianMetric S} {N : NormalData B}
    (R : Realization g P.metric N),
      ParallelFor c lorentz (hyperboloidDifferentialValue P.manifold) R

def SphericalRigidity : Prop :=
  ∀ {n k : ℕ} {c : ℝ}, 2 ≤ n + k → 0 < c →
    ∀ {A : EuclideanModel (n + k + 1)} (P : SphericalModel (n + k) (radiusValue c) A)
    {M : Type} [TopologicalSpace M] [PreconnectedSpace M] {S : SmoothManifold n .euclidean M}
    {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) F)]
    {B : SmoothVectorBundle S k ι F} {g : RiemannianMetric S} {N : NormalData B}
    (R₁ R₂ : Realization g P.metric N),
      RigidityFor (inner ℝ) (sphericalDifferentialValue P) R₁ R₂

def HyperbolicRigidity : Prop :=
  ∀ {n k : ℕ} {c : ℝ}, 2 ≤ n + k → c < 0 →
    ∀ (P : HyperboloidModel (n + k) (radiusValue c))
    {M : Type} [TopologicalSpace M] [PreconnectedSpace M] {S : SmoothManifold n .euclidean M}
    {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) F)]
    {B : SmoothVectorBundle S k ι F} {g : RiemannianMetric S} {N : NormalData B}
    (R₁ R₂ : Realization g P.metric N),
      RigidityFor lorentz (hyperboloidDifferentialValue P.manifold) R₁ R₂

end Specs.Geo0702.Immersion.QuadricRigidity
