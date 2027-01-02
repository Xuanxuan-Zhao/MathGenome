import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletKernels

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.DirichletKernels
open RicciFlow Geometry Pointed
local instance adjointLimitMeasurableSpace (M : Manifold) : MeasurableSpace M := borel M

def adjointTestLimit : Prop :=
  ∀ {M : Manifold} {A : ℕ → Manifold} {q : M} {p : ∀ n, A n}
    (C : Comparison q p) (a b : ℝ), a < b →
    ∀ (g : ℝ → RiemannianMetric M) (G : ∀ n, ℝ → RiemannianMetric (A n)),
    IsFlow g (Icc a b) → (∀ᶠ n in atTop, IsFlow (G n) (Icc a b)) →
    flowAlong C (fun _ => Icc a b) G (Icc a b) g →
    ∀ (D : Set M), Domain D q →
    ∀ (V : ∀ t, Volume (g t)) (W : ∀ n t, Volume (G n t))
      (u : ℝ → M → ℝ) (v : ∀ n, ℝ → A n → ℝ),
    Kernel V D a b q u →
    (∀ᶠ n in atTop, Kernel (W n) (C.map n '' D) a b (p n) (v n)) →
    ∀ s ∈ Ico a b, ∀ φ, Test D φ → ∃ h, Adjoint g D s b φ h ∧
      Tendsto (fun n => ∫ x in D, φ x * v n s (C.map n x) ∂(V s).measure.μ)
        atTop (𝓝 (h b q))

end IndexGeometry.GEO12.DirichletKernels
