import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_10

noncomputable section
namespace IndexGeometry.GEO12.D01_10
open Forms Geometry Kahler C0504.Direct.Local
open scoped Matrix Matrix.Norms.Elementwise

variable {M : Manifold} {W : SmoothBundle M ℂ}

def tangentArray {A : ComplexAtlas M} {g : RiemannianMetric M}
    (E : Adapted A g) (x : M) (i j : Fin M.dim) : KahlerLift.CM M.dim :=
  Matrix.of fun a b =>
    coord E x a (curvature g (extend x (E.b x i)) (extend x (E.b x j)) (axisE E b) x)

def CanonicalCurvature (A : ComplexAtlas M) (g : RiemannianMetric M)
    (D : W.Connection) (x : M) (Q : Getzler.Ball (2*A.n) W.rank) : Prop :=
  ∃ E : Adapted A g, x ∈ E.U ∧
    ∃ P T : Getzler.Coef W.rank, P * T = 1 ∧ T * P = 1 ∧
    ∀ i j : Fin M.dim,
      let e := finCongr A.dimension
      let B := tangentArray E x i j
      Bᴴ = -B ∧
      (Getzler.pd (e i) (Q.LC (e j)) 0 - Getzler.pd (e j) (Q.LC (e i)) 0).submatrix e e =
        KahlerLift.realify (A.dimension.symm ▸ even_two_mul A.n) B ∧
      Getzler.pd (e i) (Q.L (e j)) 0 - Getzler.pd (e j) (Q.L (e i)) 0 = B.trace ∧
      Getzler.pd (e i) (Q.W (e j)) 0 - Getzler.pd (e j) (Q.W (e i)) 0 =
        P * Characteristic.bundleMatrix D x (E.b x i) (E.b x j) * T

end IndexGeometry.GEO12.D01_10

namespace Specs.IndexGeometry.GEO12.D01_10
open _root_.IndexGeometry.GEO12
open Forms Geometry Kahler C0504.Direct.Local _root_.IndexGeometry.GEO12.D01_10

def canonicalDensity : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (A : ComplexAtlas M) (g : RiemannianMetric M),
    IsKahler A g → ∀ {W : SmoothBundle M ℂ} (H : HolomorphicBundle A W)
    (h : W.Metric) (D : W.Connection), Integration.Compatible D h →
    Represents H D (fun a => form A (gramH H h a)) →
    ∀ (x : M) (Q : Getzler.Ball (2*A.n) W.rank), CanonicalCurvature A g D x Q →
    ∀ F : Adapted A g, x ∈ F.U →
      SupertraceDensity.density Q (fun _ => true) = integrand D F x

end Specs.IndexGeometry.GEO12.D01_10
