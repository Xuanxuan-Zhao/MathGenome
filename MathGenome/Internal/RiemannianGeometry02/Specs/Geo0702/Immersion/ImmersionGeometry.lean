import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.ImmersionData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GaussCodazziRicci
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurveCovariantDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Specs.Geo0702.Immersion.ImmersionGeometry

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.MetricSplittingData
  P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.GaussWeingartenData
  P202.CurveConnectionData
open Specs.Geo0702.Immersion.ImmersionData

universe u
variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N} {F : M → N}
  {i : SmoothImmersion S T F} {g : RiemannianMetric S} {h : RiemannianMetric T}

def InducedMetric : Prop := InducedMetricExists.{u}

def ShapeSelfAdjoint (G : Geometry i g h) : Prop :=
  ∀ p ξ v w, pairing g p (G.shape p ξ v) w = pairing g p v (G.shape p ξ w)

/-- The complete derivative of the tangent and normal components under the
canonical smooth sum isomorphism. -/
def GaussWeingarten (G : Geometry i g h) (C : Connection (tangentBundle S)) : Prop :=
  letI := (ambientBundle i).space.topology
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  ∀ (X Y : Field S) (ξ : Section (normalSpace i G.ambientMetric G.splitting).bundle),
    ∃ V : Section (ambientBundle i).space.bundle,
      (∀ p, V.val p = i.differential p (Y.val p) + (ξ.val p).val) ∧
      ∀ p, (G.ambientConnection.cov X V).val p =
        i.differential p ((C.cov X Y).val p - G.shape p (ξ.val p) (X.val p)) +
          (G.secondFundamental p (X.val p) (Y.val p)).val +
          ((G.normalConnection.cov X ξ).val p).val

/-- The smooth comparison of the two normal bundles is the identity in the
ambient fibers. Under this identification all the induced data agree. -/
def SplittingIndependent (G H : Geometry i g h) : Prop :=
  letI := (ambientBundle i).space.topology
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  letI := (normalSpace i H.ambientMetric H.splitting).topology
  ∃ Φ : SmoothBundleIso (normalSpace i G.ambientMetric G.splitting).bundle
      (normalSpace i H.ambientMetric H.splitting).bundle,
    (∀ p ξ, (Φ.equiv p ξ).val = ξ.val) ∧
    (∀ p x, tangentProjection i G.ambientMetric G.splitting p x =
      tangentProjection i H.ambientMetric H.splitting p x) ∧
    (∀ p x, Φ.equiv p (normalProjection i G.ambientMetric G.splitting p x) =
      normalProjection i H.ambientMetric H.splitting p x) ∧
    G.ambientConnection = H.ambientConnection ∧
    (∀ p ξ η, H.normalMetric.form p (Φ.equiv p ξ) (Φ.equiv p η) =
      G.normalMetric.form p ξ η) ∧
    (∀ (X : Field S) (ξ : Section (normalSpace i G.ambientMetric G.splitting).bundle)
      (η : Section (normalSpace i H.ambientMetric H.splitting).bundle),
      (∀ p, η.val p = Φ.equiv p (ξ.val p)) →
      ∀ p, (H.normalConnection.cov X η).val p = Φ.equiv p ((G.normalConnection.cov X ξ).val p)) ∧
    (∀ p v w, Φ.equiv p (G.secondFundamental p v w) = H.secondFundamental p v w) ∧
    (∀ p ξ v, H.shape p (Φ.equiv p ξ) v = G.shape p ξ v)

/-- Covariant differentiation along the image curve, for arbitrary fields with
covariant derivatives along the source curve. The within derivative includes
one-sided endpoint derivatives. -/
def GaussWeingartenAlong (G : Geometry i g h) (C : Connection (tangentBundle S)) : Prop :=
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  ∀ (c : ℝ → M) (J : Set ℝ) (t : ℝ), t ∈ J → UniqueDiffWithinAt ℝ J t →
    ∀ (v : TangentSpace S (c t)), HasVelocityWithinAt S c J t v →
    ∀ (Y : (s : ℝ) → TangentSpace S (c s))
      (ξ : (s : ℝ) → NormalFiber i G.ambientMetric (c s))
      (dY : TangentSpace S (c t)) (dξ : NormalFiber i G.ambientMetric (c t)),
    HasCovariantDerivativeWithinAt C c Y J t dY →
    HasCovariantDerivativeWithinAt G.normalConnection c ξ J t dξ →
    HasCovariantDerivativeWithinAt G.ambientLeviCivita (F ∘ c)
      (fun s => i.differential (c s) (Y s) + (ξ s).val) J t
      (i.differential (c t) (dY - G.shape (c t) (ξ t) v) +
        (G.secondFundamental (c t) v (Y t)).val + dξ.val)

/-- The data used by the curvature equations on the very same bundles. -/
def CurvatureGeometry (G : Geometry i g h) (C : Connection (tangentBundle S)) : Prop :=
  letI := (ambientBundle i).space.topology
  letI := G.splitting.orthogonal.right.topology
  ∃ K : P202.CurvatureEquationsData.Geometry i (ambientBundle i)
      G.ambientMetric G.splitting g C G.ambientConnection,
    K.CN = G.normalConnection ∧ K.B = G.secondFundamental ∧ K.A = G.shape

def ShapeSelfAdjointType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N} {F : M → N}
    {i : SmoothImmersion S T F} {g : RiemannianMetric S} {h : RiemannianMetric T},
    ∀ (G : Geometry i g h), ShapeSelfAdjoint G

def GaussWeingartenType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N} {F : M → N}
    {i : SmoothImmersion S T F} {g : RiemannianMetric S} {h : RiemannianMetric T},
    ∀ (G : Geometry i g h) (C : Connection (tangentBundle S)),
      IsLeviCivita g C → GaussWeingarten G C

def SplittingIndependentType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N} {F : M → N}
    {i : SmoothImmersion S T F} {g : RiemannianMetric S} {h : RiemannianMetric T},
    ∀ (G H : Geometry i g h), SplittingIndependent G H

def GaussWeingartenAlongType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N} {F : M → N}
    {i : SmoothImmersion S T F} {g : RiemannianMetric S} {h : RiemannianMetric T},
    ∀ (G : Geometry i g h) (C : Connection (tangentBundle S)),
      IsLeviCivita g C → GaussWeingartenAlong G C

def CurvatureGeometryType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N} {F : M → N}
    {i : SmoothImmersion S T F} {g : RiemannianMetric S} {h : RiemannianMetric T},
    ∀ (G : Geometry i g h) (C : Connection (tangentBundle S)),
      IsLeviCivita g C → CurvatureGeometry G C

end Specs.Geo0702.Immersion.ImmersionGeometry
