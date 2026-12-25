import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SpaceForms

set_option autoImplicit false

noncomputable section

namespace JointGeometry.PoincareBallSpecs

open P202.HyperboloidData (Spatial Ambient spatialDot)
open JointGeometry.SpaceFormSpecs (Hyperboloid lorentz IsInducedHyperboloidMetric lengthDistance)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData P202.MetricData P202.CurveData
open Set

/-- The Euclidean squared norm in the spatial tuple coordinates. -/
def normSq {n : ℕ} (p : Spatial n) : ℝ := spatialDot p p

def domain (n : ℕ) : Set (Spatial n) := {p | normSq p < 1}

abbrev Ball (n : ℕ) := ↥(domain n)

/-- The paper's ball map, storing the time coordinate last. -/
def toHyperboloid {n : ℕ} (p : Spatial n) : Ambient n :=
  ((2 / (1 - normSq p)) • p, (1 + normSq p) / (1 - normSq p))

def fromHyperboloid {n : ℕ} (X : Ambient n) : Spatial n :=
  (X.2 + 1)⁻¹ • X.1

def ballMetric {n : ℕ} (p v w : Spatial n) : ℝ :=
  4 * spatialDot v w / (1 - normSq p)^2

namespace Expected

def domainType := (n : ℕ) → Set (Spatial n)
def domainValue : domainType := domain

def BallType := ℕ → Type
def BallValue : BallType := Ball

def toHyperboloidType := {n : ℕ} → Spatial n → Ambient n
def toHyperboloidValue : toHyperboloidType := @toHyperboloid

def fromHyperboloidType := {n : ℕ} → Ambient n → Spatial n
def fromHyperboloidValue : fromHyperboloidType := @fromHyperboloid

def ballMetricType := {n : ℕ} → Spatial n → Spatial n → Spatial n → ℝ
def ballMetricValue : ballMetricType := @ballMetric

def coordinateIsometryType : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∃ e : Ball n ≃ Hyperboloid n,
      (∀ p, (e p).val = toHyperboloid p.val) ∧
      (∀ X, (e.symm X).val = fromHyperboloid X.val) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (toHyperboloid (n := n)) (domain n) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fromHyperboloid (n := n)) {X | -1 < X.2} ∧
      ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Spatial n => fromHyperboloid (P202.HyperboloidData.graphPoint 1 x)) ∧
      ∀ (p : Ball n) (v w : Spatial n),
        lorentz (fderiv ℝ toHyperboloid p.val v) (fderiv ℝ toHyperboloid p.val w) =
          ballMetric p.val v w

/-- The isometry on the original intrinsic fibers, with the literal open
ball chart and its metric, for any induced metric in the projection atlas. -/
def intrinsicIsometryType : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (T : SmoothManifold n .euclidean (Hyperboloid n)) (g : RiemannianMetric T),
    P202.ModelPolarData.HasProjectionChart T → IsInducedHyperboloidMetric g →
    ∃ (S : SmoothManifold n .euclidean (Ball n)) (h : RiemannianMetric S),
    ∃ c ∈ S.smoothStructure.val, c.source = univ ∧
      c.target = {x | x.val ∈ domain n} ∧ (∀ p, (c p).val = p.val) ∧
    ∃ A : (p : Ball n) → TangentSpace S p ≃ₗ[ℝ] Spatial n,
      (∀ p v i, A p v i = P202.ConnectionData.scalarDerivative S (fun q => q.val i) p v) ∧
      (∀ p v w, pairing h p v w = ballMetric p.val (A p v) (A p w)) ∧
    ∃ d : Diffeomorph S.smoothStructure.val T.smoothStructure.val,
      (∀ p, (d.toEquiv p).val = toHyperboloid p.val) ∧
      (∀ X, (d.toEquiv.symm X).val = fromHyperboloid X.val) ∧
    ∃ L : (p : Ball n) → TangentSpace S p →ₗ[ℝ] TangentSpace T (d.toEquiv p),
      (∀ p, IsDifferential S T d.toEquiv p (L p)) ∧
      IsMetricPreserving h g d.toEquiv L ∧
      (∀ {a b : ℝ} (γ : PiecewiseC1Curve S a b),
        ∃ δ : PiecewiseC1Curve T a b, (∀ t, δ t = d.toEquiv (γ t)) ∧
          length g δ = length h γ) ∧
      ∀ p q, lengthDistance g (d.toEquiv p) (d.toEquiv q) = lengthDistance h p q

end Expected
end JointGeometry.PoincareBallSpecs
