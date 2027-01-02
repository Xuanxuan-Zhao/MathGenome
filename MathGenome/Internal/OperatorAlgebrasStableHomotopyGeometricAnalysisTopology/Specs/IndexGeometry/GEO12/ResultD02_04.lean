import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureLimit

open MeasureTheory
open scoped ContDiff Matrix.Norms.Operator
namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.YM _root_.IndexGeometry.GEO12.YM.CurvatureRegularityD0202
open _root_.IndexGeometry.GEO12.YM.Puncture.Limit

/-- The added trivial bundle chart has coordinates x ↦ p.e (R • x).
Its frame on the overlap is the exterior frame (in every original
trivialization) followed by g. The equation identifies the smooth
potential b on the entire new chart with the given connection there. -/
def removablePunctureType : Prop :=
  ∀ {n : ℕ} {G : StructureGroup n} {p : Patch} (d : Puncture.Data p G),
    IntegrableOn d.energy (Metric.ball 0 p.R) →
    ∃ R : ℝ, 0 < R ∧ R < p.R ∧
    ∃ (A : Form p.M n 1) (F : Form p.M n 2), original d R A F ∧
    ∃ (b : X → I → Mat n) (g : X → Mat n),
      ContDiffOn ℝ ∞ b (Metric.ball 0 1) ∧
      (∀ x ∈ Metric.ball (0 : X) 1, ∀ i, b x i ∈ G.lie) ∧
      (∀ u v, ContDiffOn ℝ ∞ (fun x => g x u v) (shell 0 1)) ∧
      (∀ x ∈ shell 0 1, g x ∈ G.carrier) ∧
      ∀ x ∈ shell 0 1, ∀ i, dTest g i x = g x * b x i - pullA p R A i x * g x


noncomputable section
open _root_.IndexGeometry.GEO12 Set Metric
open scoped _root_.Manifold

structure BallChart where
  M : Manifold
  dim : M.dim = 4
  g : RiemannianMetric M
  R : ℝ
  pos : 0 < R
  e : OpenPartialHomeomorph X M
  src : e.source = ball 0 R
  smooth : ContMDiffOn 𝓘(ℝ,X) M.model ∞ e e.source
  invSmooth : ContMDiffOn M.model 𝓘(ℝ,X) ∞ e.symm e.target
  inside : Disjoint e.target (M.model.boundary M)

variable {n : ℕ} {G : StructureGroup n} {p : BallChart}

structure BallAtlas (p : BallChart) (G : StructureGroup n) where
  I : Type
  U : I → Set p.M
  opened : ∀ i, IsOpen (U i)
  cover : (⋃ i, U i) = p.e '' (ball 0 p.R \ {0})
  t : I → I → p.M → Mat n
  smooth : ∀ i j, SmoothMatrix (U i ∩ U j) (t i j)
  group : ∀ i j x, x ∈ U i ∩ U j → t i j x ∈ G.carrier
  diagonal : ∀ i x, x ∈ U i → t i i x = 1
  cocycle : ∀ i j k x, x ∈ U i ∩ U j ∩ U k → t i j x * t j k x = t i k x
  A : I → Form p.M n 1
  potential : ∀ i, SmoothOnForm (U i) (A i)
  lie : ∀ i x, x ∈ U i → ∀ v, part (A i) x v ∈ G.lie
  change : ∀ i j x, x ∈ U i ∩ U j → ∀ v,
    part (A j) x v = transform (A i) (t i j) x v
  ym : ∀ i, YangMillsOn (U i) p.g (A i)
  F : I → Form p.M n 2
  curv : ∀ i, Curvature (U i) (A i) (F i)


namespace BallAtlas
variable (d : BallAtlas p G)
open Classical in
def magnitude (x : p.M) : ℝ :=
  if h : ∃ i, x ∈ d.U i then size p.g (d.F h.choose) G x else 0


def density (p : BallChart) (z : X) :=
  let D := mfderiv 𝓘(ℝ,X) p.M.model p.e z
  Real.sqrt (Matrix.of fun i j => p.g.g (p.e z) (D (unitVec i)) (D (unitVec j))).det

def energy (z : X) := density p z * d.magnitude (p.e z) ^ 2
end BallAtlas

/-- Add a smooth trivialization near the center. On the deleted overlap,
the frame in old chart i is u i followed by g in rescaled coordinates. -/
def removablePunctureOnBallType : Prop :=
  ∀ {n : ℕ} {G : StructureGroup n} {p : BallChart} (d : BallAtlas p G),
    IntegrableOn d.energy (ball 0 p.R \ {0}) →
    ∃ (e : OpenPartialHomeomorph X p.M) (R : ℝ), 0 < R ∧
      ball 0 R ⊆ e.source ∧ e.target ⊆ p.e.target ∧ e 0 = p.e 0 ∧
      ContMDiffOn 𝓘(ℝ,X) p.M.model ∞ e e.source ∧
      ContMDiffOn p.M.model 𝓘(ℝ,X) ∞ e.symm e.target ∧
      let W := e '' (ball 0 R \ {0})
      ∃ (A : Form p.M n 1) (u : d.I → p.M → Mat n),
        SmoothOnForm W A ∧
        (∀ i, SmoothMatrix (d.U i ∩ W) (u i)) ∧
        (∀ i x, x ∈ d.U i ∩ W → u i x ∈ G.carrier ∧
          ∀ v, part A x v = transform (d.A i) (u i) x v) ∧
        (∀ i j x, x ∈ d.U i ∩ d.U j ∩ W → d.t i j x * u j x = u i x) ∧
        ∃ (b : X → I → Mat n) (g : X → Mat n),
          ContDiffOn ℝ ∞ b (ball 0 1) ∧
          (∀ x ∈ ball (0 : X) 1, ∀ i, b x i ∈ G.lie) ∧
          (∀ u v, ContDiffOn ℝ ∞ (fun x => g x u v) (shell 0 1)) ∧
          (∀ x ∈ shell 0 1, g x ∈ G.carrier) ∧
          ∀ x ∈ shell 0 1, ∀ i, dTest g i x = g x * b x i -
            part A (e (R • x)) (mfderiv 𝓘(ℝ,X) p.M.model e (R • x) (R • unitVec i)) * g x
end
end Specs.IndexGeometry.GEO12
