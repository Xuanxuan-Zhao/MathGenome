import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthGrowth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ActionMinimum
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set MeasureTheory Filter
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength

namespace IndexGeometry.GEO12.LengthFirst
variable {M : Manifold} (g : ℝ → RiemannianMetric M) (b : ℝ) (p : M)

def pull (a : M) (z : ℝ × Model M) :=
  ordinary g b p z.1 ((extChartAt M.model a).symm z.2)

def region (a : M) (b : ℝ) :=
  Ioo 0 b ×ˢ ((extChartAt M.model a).target ∩
    (extChartAt M.model a).symm ⁻¹' connectedComponent p)

def Estimate (A t : ℝ) (x : M) :=
  Real.sqrt (gradSq (g t) (ordinary g b p t) x) ≤
    A * ((Real.sqrt (b-t))⁻¹ + (distance (g t) p x).toReal / (b-t))

def Identity (t : ℝ) (x : M) :=
  -2 * deriv (fun s => ordinary g b p s x) t +
    gradSq (g t) (ordinary g b p t) x - scalar (g t) x +
    ordinary g b p t x / (b-t) = 0

/-- A smooth majorant of L with equality at the endpoint. The derivative
in forward time has the opposite sign to the terminal σ derivative. -/
def Support (t : ℝ) (x : M) (v : Tangent M x) :=
  ∃ F : ℝ → M → ℝ, F t x = leastAction g b p t x ∧
    (∀ᶠ z in 𝓝[Ici (0:ℝ) ×ˢ (univ : Set M)] (t,x),
      leastAction g b p z.1 z.2 ≤ F z.1 z.2) ∧
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry F) (Ici 0 ×ˢ univ) (t,x) ∧
    MDifferentiableAt M.model 𝓘(ℝ, ℝ) (F t) x ∧
    gradient (g t) (F t) x = (2 * Real.sqrt (b-t)) • v ∧
    HasDerivWithinAt (fun s => F s x)
      (Real.sqrt (b-t) * ((g t).g x v v - scalar (g t) x)) (Ici 0) t

end IndexGeometry.GEO12.LengthFirst

namespace Specs.IndexGeometry.GEO12.LengthFirst
open _root_.IndexGeometry.GEO12.LengthFirst

def supports : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
    Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
    ∃ A : ℝ, 0 < A ∧ ∀ (b : ℝ) (p : M) (t : ℝ) (x : M),
    RegularDomain T b p t x → ∀ γ, Admissible g b p t x γ →
    action g b t γ = leastAction g b p t x →
    ∃ v : Tangent M x, HEq (velocity γ (Icc 0 (backwardTime b t)) (backwardTime b t)) v ∧
      Support g b p t x v ∧ Real.sqrt ((g t).g x v v) ≤
        A * ((Real.sqrt (b-t))⁻¹ + (distance (g t) p x).toReal / (b-t))

def localUniform : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
    Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
    ∀ (p a : M) (c : ℝ), c ∈ Ioo 0 T → ∀ z ∈ region p a c,
      ∃ U ∈ 𝓝 z, ∃ K, ∀ b ∈ Ico c T, LipschitzOnWith K (pull g b p a) U

def firstVariation : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
    Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
    ∃ A : ℝ, 0 < A ∧ ∀ (b : ℝ) (p : M), b ∈ Ioo 0 T →
      (∀ t x, RegularDomain T b p t x →
        MDifferentiableAt M.model 𝓘(ℝ, ℝ) (ordinary g b p t) x →
        Estimate g b p A t x ∧ (0 < t → DifferentiableAt ℝ (fun s => ordinary g b p s x) t →
          Identity g b p t x)) ∧
      ∀ a : M, ∀ᵐ z ∂volume.restrict (region p a b),
        let x := (extChartAt M.model a).symm z.2
        DifferentiableAt ℝ (pull g b p a) z ∧
        MDifferentiableAt M.model 𝓘(ℝ, ℝ) (ordinary g b p z.1) x ∧
        DifferentiableAt ℝ (fun s => ordinary g b p s x) z.1 ∧
        Estimate g b p A z.1 x ∧ Identity g b p z.1 x
end Specs.IndexGeometry.GEO12.LengthFirst
