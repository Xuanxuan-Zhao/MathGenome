import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_06

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Filter Set MeasureTheory
open IndexGeometry.GEO12 IndexGeometry.GEO12.MeanFlow

namespace IndexGeometry.GEO12.TangentFlow
variable {M L : Manifold} {m : ℕ}

def time (t₀ r s : ℝ) := t₀ + s / r ^ 2

def blowup (F : ℝ → M → Ambient m) (x₀ : Ambient m) (t₀ r s : ℝ) (x : M) :=
  r • (F (time t₀ r s) x - x₀)

def smoothProper (N : ℝ → L → Ambient m) : Prop :=
  Nonempty L ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod L.model) 𝓘(ℝ, Ambient m) ∞
    (Function.uncurry N) (Iio 0 ×ˢ univ) ∧
  ∀ s < 0, hypersurface (N s) ∧ IsProperMap (N s)

def tailMass (P : Geometry.ChartPartition M) (f : M → Ambient m) (R : ℝ) : ℝ :=
  Integration.chartSum P fun a x =>
    if R < ‖f x‖ then huiskenKernel 0 0 (-1) (f x) *
      Real.sqrt (inducedGram f x (Geometry.chartFrame a x)).det else 0

def uniformTails (P : Geometry.ChartPartition M) (G : ℕ → ℝ → M → Ambient m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, tailMass P (G j (-1)) R < ε

/-- A single affine plane, counted once on the parameter manifold. -/
def singlePlane (f : L → Ambient m) : Prop :=
  Function.Injective f ∧ ∃ (n : Ambient m) (c : ℝ), ‖n‖ = 1 ∧
    range f = {x | ⟪x,n⟫_ℝ = c}

end IndexGeometry.GEO12.TangentFlow

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.TangentFlow

/-- The convergent subsequence is reindexed by ℕ. -/
def smoothTangentFlow : Prop :=
  ∀ {M L : Manifold} {m q : ℕ} {I : Set ℝ} {F : ℝ → M → Ambient m}
    {N : ℝ → L → Ambient m} {x₀ : Ambient m} {t₀ : ℝ} {r : ℕ → ℝ},
    closedMCF I F → I ∈ 𝓝[<] t₀ → Tendsto r atTop atTop → smoothProper N →
    smoothLocalImmersionConvergence (fun j => {s | time t₀ (r j) s ∈ I})
      (fun j => blowup F x₀ t₀ (r j)) N q →
    smoothMCF (Iio 0) N ∧
    (∀ s < 0, ∀ x, Huisken.defect (N s) 0 |s| x = 0) ∧
    (∀ s < 0, range (N s) = (fun y => Real.sqrt |s| • y) '' range (N (-1))) ∧
    (q = 1 → ∀ (P : Geometry.ChartPartition M) (θ : ℝ),
      uniformTails P (fun j => blowup F x₀ t₀ (r j)) →
      hasGaussianDensity P I F x₀ t₀ θ → 1 < θ → ¬ singlePlane (N (-1)))
end Specs.IndexGeometry.GEO12
