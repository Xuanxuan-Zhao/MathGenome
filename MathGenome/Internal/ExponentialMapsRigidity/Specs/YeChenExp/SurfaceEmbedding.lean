import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CoverTower
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch10.Mobius

open Set Function Filter Topology
open D12Complex (sphereInfty)

namespace Specs.YeChenExp.SurfaceEmbedding

open Base (Sphere finiteChart)
open Geometry (HolomorphicInChartsOn planeCharts)
open PathSurface (Surface charts basepoint CoordinateDisk sheet)
open CoverTower (Tower)
open Limits (CompactConvergesOn HolomorphicConvergesOn)

/-- Normalized finite coordinates of the endpoint maps, with one coordinate
on the base sheet used for every derivative normalization. -/
def normalizedTowerMaps_type : Prop :=
  ∀ {U : Set Sphere} {u : U} (T : Tower U u)
    (c : PartialEquiv (Surface u) ℂ), c ∈ charts u → basepoint u ∈ c.source →
    (∀ n (D : CoordinateDisk U) (y : U) (a : Path.Homotopic.Quotient u y),
      y ∈ D.carrier → InjOn (T.endpoint n) (sheet a D.carrier)) →
    ∃ (p : ℕ → Sphere) (M : ℕ → D12Complex.Mobius.Coefficients)
      (b d : ℕ → ℂ) (f : ℕ → Surface u → ℂ),
      (∀ n, p n ∉ T.domain n ∧ D12Complex.Mobius.Regular (M n) ∧
        D12Complex.Mobius.mobiusMap (M n) (p n) = sphereInfty ∧ d n ≠ 0 ∧
        (∀ x, f n x =
          (finiteChart (D12Complex.Mobius.mobiusMap (M n) (T.endpoint n x)) - b n) / d n) ∧
        HolomorphicInChartsOn (charts u) planeCharts univ (f n) ∧
        f n (basepoint u) = 0 ∧ deriv (f n ∘ c.symm) (c (basepoint u)) = 1) ∧
      (∀ n a, a ∈ charts u → InjOn (f n) a.source) ∧
      (∀ n x y, f n x = f n y ↔ T.endpoint n x = T.endpoint n y)

/-- A single subsequence works on every lifted sheet and on every compact
subset of the surface. The limit is a biholomorphism onto its plane image. -/
def surfaceEmbedding_type : Prop :=
  ∀ {U : Set Sphere} {u : U} (T : Tower U u)
    (c : PartialEquiv (Surface u) ℂ), c ∈ charts u → basepoint u ∈ c.source →
    (∀ n (D : CoordinateDisk U) (y : U) (a : Path.Homotopic.Quotient u y),
      y ∈ D.carrier → InjOn (T.endpoint n) (sheet a D.carrier)) →
    (∀ x y : Surface u, x ≠ y →
      ∃ (A B : Set (Surface u)) (N : ℕ),
        IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧
        ∀ n ≥ N, Disjoint (T.endpoint n '' A) (T.endpoint n '' B)) →
    ∃ (p : ℕ → Sphere) (M : ℕ → D12Complex.Mobius.Coefficients)
      (b d : ℕ → ℂ) (f : ℕ → Surface u → ℂ)
      (φ : ℕ → ℕ) (F : Surface u → ℂ) (G : ℂ → Surface u),
      (∀ n, p n ∉ T.domain n ∧ D12Complex.Mobius.Regular (M n) ∧
        D12Complex.Mobius.mobiusMap (M n) (p n) = sphereInfty ∧ d n ≠ 0 ∧
        (∀ x, f n x =
          (finiteChart (D12Complex.Mobius.mobiusMap (M n) (T.endpoint n x)) - b n) / d n) ∧
        HolomorphicInChartsOn (charts u) planeCharts univ (f n) ∧
        f n (basepoint u) = 0 ∧ deriv (f n ∘ c.symm) (c (basepoint u)) = 1) ∧
      StrictMono φ ∧ CompactConvergesOn atTop (fun _ => univ) univ (f ∘ φ) F ∧
      (∀ a ∈ charts u, HolomorphicConvergesOn atTop (fun _ => a.target) a.target
        (fun n => f (φ n) ∘ a.symm) (F ∘ a.symm)) ∧
      IsOpenEmbedding F ∧ IsSimplyConnected (range F) ∧
      HolomorphicInChartsOn (charts u) planeCharts univ F ∧
      MapsTo G (range F) univ ∧ LeftInvOn G F univ ∧ RightInvOn G F (range F) ∧
      HolomorphicInChartsOn planeCharts (charts u) (range F) G ∧
      F (basepoint u) = 0 ∧ deriv (F ∘ c.symm) (c (basepoint u)) = 1

end Specs.YeChenExp.SurfaceEmbedding
