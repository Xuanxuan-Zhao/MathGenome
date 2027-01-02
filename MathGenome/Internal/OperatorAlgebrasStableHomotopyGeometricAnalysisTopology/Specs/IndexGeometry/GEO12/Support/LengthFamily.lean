import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthAddition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthIntegral

noncomputable section
open scoped Manifold ContDiff
open MeasureTheory Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.MetricVariation
open IndexGeometry.GEO12.LengthAddition IndexGeometry.GEO12.Support.LengthIntegral

namespace IndexGeometry.GEO12.Support.LengthFamily
variable {M : Manifold}

def Transport (g : ℝ → RiemannianMetric M) (t₀ b : ℝ) (c : ℝ → M)
    (V : ∀ r, Tangent M (c r)) : Prop :=
  ∀ r ∈ Icc 0 b,
    let h := g (t₀-r^2)
    HasDerivWithinAt (fun q => components (c r) (c q) (V q))
      (components (c r) (c r) ((-2*r) • sharp h (c r) (ricci h (c r) (V r)) -
        leviCivita h (Geometry.extend (c r) (V r)) (c r) (velocity c (Icc 0 b) r)))
      (Icc 0 b) r

def densityAt (g : ℝ → RiemannianMetric M) (t₀ b : ℝ) (a : M → ℝ → M)
    (z : M) (r : ℝ) : ℝ :=
  speedSq (g (t₀-r^2)) (a z) (Icc 0 b) r / 2 + 2*r^2*scalar (g (t₀-r^2)) (a z r)

structure Family (g : ℝ → RiemannianMetric M) (t₀ u b : ℝ) (p y : M)
    (U : Set M) (c : ℝ → M) (V : Fin M.dim → ∀ r, Tangent M (c r))
    (a : M → ℝ → M) : Prop where
  smooth : ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) M.model ∞
    (fun q : M × ℝ => a q.1 q.2) (U ×ˢ Icc 0 b)
  center : a y = c
  start : ∀ z ∈ U, a z 0 = p
  finish : ∀ z ∈ U, a z b = z
  jets : ∀ i, ∃ z : ℝ → M, ContMDiffAt 𝓘(ℝ, ℝ) M.model ∞ z 0 ∧ z 0 = y ∧
    RadialJet (g u) (c b) (V i b) z ∧
    ∀ r ∈ Icc 0 b, RadialJet (g (t₀-r^2)) (c r) ((r/b) • V i r) (fun v => a (z v) r)

end IndexGeometry.GEO12.Support.LengthFamily

namespace Specs.IndexGeometry.GEO12.Support.LengthFamily
open _root_.IndexGeometry.GEO12.Support.LengthFamily

def uniformFamily : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T t₀ : ℝ) (p : M) (t : ℝ) (x : M),
    Closed M → IsFlow g (Ico 0 T) → RegularDomain T t₀ p t x →
    ∃ (J : Set ℝ) (U : Set M) (C : ℝ), IsOpen J ∧ t ∈ J ∧ IsOpen U ∧ x ∈ U ∧ 0 < C ∧
      ∀ u ∈ J, ∀ y ∈ U, RegularDomain T t₀ p u y →
        ∀ γ, Admissible g t₀ p u y γ → action g t₀ u γ = leastAction g t₀ p u y →
          let b := Real.sqrt (backwardTime t₀ u)
          let c := fun r : ℝ => γ (r^2)
          ∀ (E : Frame M (c b)), orthonormal (g u) (c b) E →
          ∀ V : Fin M.dim → ∀ r, Tangent M (c r),
          (∀ i, V i b = E i) → (∀ i, Transport g t₀ b c (V i)) →
          ∃ a, Family g t₀ u b p y U c V a ∧
            DensityBounds (g u) U b (densityAt g t₀ b a)
              (fun r => C * (1 + speedSq (g t₀) c (Icc 0 b) r)) ∧
            let f := fun z => (∫ r in Icc 0 b, densityAt g t₀ b a z r) / (2*b)
            ScalarOn M U f ∧ ∀ z ∈ U, ∀ v : Tangent M z,
              |hess (g u) f z v v| ≤ C * (g u).g z v v

end Specs.IndexGeometry.GEO12.Support.LengthFamily
