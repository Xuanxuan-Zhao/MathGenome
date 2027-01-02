import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SupertraceDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalSpinForms

noncomputable section
namespace IndexGeometry.GEO12.SignatureRadial
open Getzler Geometry
open scoped _root_.Manifold ContDiff Topology Matrix.Norms.Elementwise

abbrev rank (n : ℕ) := Fintype.card (Spin.Word n)

def dual {n : ℕ} (A : Spin.Rotation n) : Coef (rank n) :=
  Matrix.reindex (Fintype.equivFin (Spin.Word n)) (Fintype.equivFin (Spin.Word n))
    (-(LocalSpinForms.lift (A.map Complex.ofReal)).transpose)

variable {M : Manifold}

structure Model (g : RiemannianMetric M) (o : Orientation M) (k : ℕ) (p : M) where
  dim : 2*(2*k) = M.dim
  Q : Ball (2*(2*k)) (rank (2*(2*k)))
  chart : OpenPartialHomeomorph (X (2*(2*k))) M
  center : chart 0 = p
  mem : 0 ∈ chart.source
  smooth : ContMDiffOn 𝓘(ℝ, X (2*(2*k))) M.model ∞ chart chart.source
  inverse : ContMDiffOn M.model 𝓘(ℝ, X (2*(2*k))) ∞ chart.symm chart.target
  metric : ∀ᶠ x in 𝓝 0, ∀ u v,
    let d := mfderiv 𝓘(ℝ, X (2*(2*k))) M.model chart x
    g.g (chart x) (d u) (d v) =
      ∑ i, (Q.θ x).mulVec u i * (Q.θ x).mulVec v i
  b : ∀ y : M, Frame M y
  frame : ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ FrameOn M U b ∧
    ∀ y ∈ U, orthonormal g y (b y) ∧ o.sign y (b y) = 1
  differential : ∀ᶠ x in 𝓝 0, ∀ i : Fin (2*(2*k)),
    mfderiv 𝓘(ℝ, X (2*(2*k))) M.model chart x (Pi.single i 1) =
      ∑ a, Q.θ x a i • b (chart x) (Fin.cast dim a)
  connection : ∀ᶠ x in 𝓝 0, ∀ i a j,
    Q.LC i x a j = g.g (chart x)
      (leviCivita g (fun y => b y (Fin.cast dim j)) (chart x)
        (mfderiv 𝓘(ℝ, X (2*(2*k))) M.model chart x (Pi.single i 1)))
      (b (chart x) (Fin.cast dim a))
  detLine : Q.L = 0
  twist : ∀ᶠ x in 𝓝 0, ∀ i, Q.W i x = dual (Q.LC i x)
  curvature : ∀ i j a d,
    pd i (Q.LC j) 0 a d - pd j (Q.LC i) 0 a d =
      g.g p (Geometry.curvature g (extend p (b p (Fin.cast dim i)))
        (extend p (b p (Fin.cast dim j))) (extend p (b p (Fin.cast dim d))) p)
        (b p (Fin.cast dim a))

def modelExistsType : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g : RiemannianMetric M) (o : Orientation M)
    (k : ℕ), M.dim = 4*k → 0 < M.dim → ∀ p : M, Nonempty (Model g o k p)

end IndexGeometry.GEO12.SignatureRadial
