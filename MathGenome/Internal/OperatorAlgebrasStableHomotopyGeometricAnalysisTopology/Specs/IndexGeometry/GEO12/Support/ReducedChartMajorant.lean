import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedLimit
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.OrdinaryChartCalculus IndexGeometry.GEO12.ReducedLimit
namespace Specs.IndexGeometry.GEO12.ReducedChartMajorant

def chartMajorant : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (q : M) (f : ℝ → M → ℝ),
  M.model.boundary M = ∅ → IsFlow g (Iio 0) → identities g q f →
  ∀ (a : M) (ρ : M → ℝ), ContMDiff M.model 𝓘(ℝ, ℝ) ∞ ρ → (∀ x, 0 ≤ ρ x) →
  HasCompactSupport ρ → tsupport ρ ⊆ (extChartAt M.model a).source →
  ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → (∀ t, 0 ≤ η t) → HasCompactSupport η →
  tsupport η ⊆ Iio 0 → ∀ P c : ℝ → ℝ, Continuous P → Continuous c →
  let E := extChartAt M.model a
  let U := {z : Terminal.Z M.dim | z.1 0 < 0 ∧ z.2 ∈ E.target}
  let G := field g a
  let u := Terminal.gaussian (lift a f)
  let R := lift a (fun t => scalar (g t))
  let J := SupportDistribution.density G
  let φ := fun z : Terminal.Z M.dim => η (z.1 0) * E.target.indicator (ρ ∘ E.symm) z.2
  let B := fun z => (-P (u z) * Terminal.dt φ z + R z * (P (u z) - u z * c (u z)) * φ z -
    c (u z) * SupportDistribution.pairing G u φ z) * J z
  let H := fun t => ∫ y in E.target, B (fun _ => t,y)
  let v := fun t => density (-t) (f t)
  SupportDistribution.test U φ ∧ (∀ z ∈ U, 0 ≤ φ z) ∧ IntegrableOn B U ∧
  IntegrableOn H (Iio 0) ∧ (∫ t in Iio 0, H t) = ∫ z in U, B z ∧
  ∀ᵐ t ∂volume.restrict (Iio (0 : ℝ)), IntegrableOn (fun y => B (fun _ => t,y)) E.target ∧
    ∀ᵐ y ∂volume.restrict E.target,
      let x := E.symm y
      B (fun _ => t,y) = J (fun _ => t,y) * (-P (v t x) * deriv η t * ρ x +
        scalar (g t) x * (P (v t x) - v t x * c (v t x)) * (η t * ρ x) -
        c (v t x) * (η t * d ρ x (gradient (g t) (v t) x)))
end Specs.IndexGeometry.GEO12.ReducedChartMajorant
