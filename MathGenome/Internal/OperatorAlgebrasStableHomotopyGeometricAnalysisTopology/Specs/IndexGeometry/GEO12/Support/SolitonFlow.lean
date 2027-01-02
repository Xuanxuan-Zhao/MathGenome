import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pullback

noncomputable section
open Set IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry
open IndexGeometry.GEO12.Pullback IndexGeometry.GEO12.RicciFlow
namespace IndexGeometry.GEO12.SolitonFlow
variable {M : Manifold}

def drift (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ) (t : ℝ) : TangentField M :=
  fun x => -gradient (g t) (f t) x

/-- Linear growth is measured in a fixed complete comparison metric on the strip.
Uniform equivalence is only needed to change the choice of comparison metric. -/
structure Strip (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ)
    (τ : ℝ → ℝ) (a b : ℝ) : Prop where
  boundary : M.model.boundary M = ∅
  lt : a < b
  flow : IsFlow g (Icc a b)
  pos : ∀ t ∈ Icc a b, 0 < τ t
  rate : ∀ t ∈ Icc a b, HasDerivWithinAt τ (-1) (Icc a b) t
  smooth : SmoothFieldOnStrip (Icc a b) (drift g f)
  growth : ∃ h : RiemannianMetric M, CompleteMetric h ∧ LinearGrowth h (Icc a b) (drift g f)
  equation : ∀ t ∈ Icc a b, ∀ (x : M) (v w : Tangent M x),
    ricci (g t) x v w + (g t).g x (leviCivita (g t) (gradient (g t) (f t)) x v) w =
      (g t).g x v w / (2 * τ t)

def Similar (g : ℝ → RiemannianMetric M) (τ : ℝ → ℝ) (s t : ℝ) (φ : Auto M) :=
  ∀ (x : M) (v w : Tangent M x),
    (g t).g (φ x) (push φ x v) (push φ x w) / τ t = (g s).g x v w / τ s

def Flat (h : RiemannianMetric M) :=
  ∀ (x : M) (u v w z : Tangent M x), rm h x u v w z = 0

end IndexGeometry.GEO12.SolitonFlow
open IndexGeometry.GEO12.SolitonFlow
namespace Specs.IndexGeometry.GEO12.SolitonFlow

def selfSimilar : Prop :=
  ∀ {M : Manifold} {g : ℝ → RiemannianMetric M} {f : ℝ → M → ℝ}
    {τ : ℝ → ℝ} {a b : ℝ}, Strip g f τ a b → ∀ s ∈ Icc a b,
    ∃ φ : ℝ → Auto M, Generates (Icc a b) (drift g f) φ ∧
      (∀ x, φ s x = x) ∧ Family (Icc a b) (fun t => (φ t).symm) ∧
      ∀ t ∈ Icc a b, Similar g τ s t (φ t)

def flatThroughZero : Prop :=
  ∀ {M : Manifold} {g : ℝ → RiemannianMetric M} {f : ℝ → M → ℝ}
    {a T : ℝ}, a < T →
    (∀ b ∈ Ioo a T, Strip g f (fun t => T - t) a b) →
    (∀ (x : M) (v w : Tangent M x), ContinuousWithinAt (fun t => (g t).g x v w) (Icc a T) T) →
    (∃ C : ℝ, ∀ t ∈ Ico a T, ∀ x, rmNorm (g t) x ≤ C) →
    ∀ t ∈ Icc a T, Flat (g t)

end Specs.IndexGeometry.GEO12.SolitonFlow
