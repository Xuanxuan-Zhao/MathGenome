import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakCoordinates
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.UniformSpace.UniformConvergence

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace Specs.YeChenExp.WeakPass

open Base WeakData

/-- Weak (L^2) convergence against all square integrable tests. Complex
bilinear pairings are equivalent to the usual sesquilinear pairings. -/
def WeakL2ConvergesOn {ι : Type} (l : Filter ι) (U : Set ℂ)
    (v : ι → ℂ → ℂ) (w : ℂ → ℂ) : Prop :=
  MemLp w 2 (planeArea.restrict U) ∧
  (∀ᶠ i in l, MemLp (v i) 2 (planeArea.restrict U)) ∧
  ∀ φ : ℂ → ℂ, MemLp φ 2 (planeArea.restrict U) →
    Tendsto (fun i => ∫ z in U, v i z * φ z ∂planeArea) l
      (𝓝 (∫ z in U, w z * φ z ∂planeArea))

def WeakL2ConvergesOn_type :=
  {ι : Type} → Filter ι → Set ℂ → (ι → ℂ → ℂ) → (ℂ → ℂ) → Prop

/-- Uniform convergence in the chordal metric with the topology of the sphere. -/
def SphericallyUniformly {ι : Type} (l : Filter ι)
    (H : ι → Sphere → Sphere) (h : Sphere → Sphere) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ p, chordal (H i p) (h p) < ε

def SphericallyUniformly_type :=
  {ι : Type} → Filter ι → (ι → Sphere → Sphere) → (Sphere → Sphere) → Prop

def weak_gradient_limit_type : Prop :=
  ∀ {ι : Type} {l : Filter ι} [l.NeBot] {U : Set ℂ}
    {f : ι → ℂ → ℂ} {h : ℂ → ℂ} {dx dy : ι → ℂ → ℂ},
    IsOpen U → IsCompact (closure U) → ContinuousOn h (closure U) →
    TendstoUniformlyOn f h l U →
    (∀ᶠ i in l, HasWeakGradientOn U (f i) (dx i) (dy i)) →
    (∃ C : ℝ≥0, ∀ᶠ i in l, eLpNorm (dx i) 2 (planeArea.restrict U) ≤ C ∧
      eLpNorm (dy i) 2 (planeArea.restrict U) ≤ C) →
    ∃ x y, HasWeakGradientOn U h x y ∧
      WeakL2ConvergesOn l U dx x ∧ WeakL2ConvergesOn l U dy y

def weak_beltrami_limit_type : Prop :=
  ∀ {ι : Type} {l : Filter ι} [l.NeBot] {U : Set ℂ}
    {dx dy β : ι → ℂ → ℂ} {x y b : ℂ → ℂ} {k : ℝ},
    IsOpen U →
    WeakL2ConvergesOn l U dx x → WeakL2ConvergesOn l U dy y →
    (∃ C : ℝ≥0, ∀ᶠ i in l, eLpNorm (dx i) 2 (planeArea.restrict U) ≤ C ∧
      eLpNorm (dy i) 2 (planeArea.restrict U) ≤ C) →
    AEMeasurable b (planeArea.restrict U) →
    (∀ᵐ z ∂planeArea.restrict U, ‖b z‖ ≤ k) →
    (∀ᶠ i in l, MemLp (fun z => β i z - b z) 2 (planeArea.restrict U)) →
    Tendsto (fun i => eLpNorm (fun z => β i z - b z) 2 (planeArea.restrict U)) l (𝓝 0) →
    (∀ᶠ i in l, ∀ᵐ z ∂planeArea.restrict U,
      wirtingerBar (dx i z) (dy i z) = β i z * wirtinger (dx i z) (dy i z)) →
    ∀ᵐ z ∂planeArea.restrict U, wirtingerBar (x z) (y z) = b z * wirtinger (x z) (y z)

/-- Energy compactness on every relatively compact open subset of a valid
coordinate domain. The columns in the hypothesis are those used in the energy. -/
def spherical_chart_bounds_type : Prop :=
  ∀ {ι : Type} {l : Filter ι} [l.NeBot] {H : ι → Sphere → Sphere} {h : Sphere → Sphere}
    {dx dy : ι → SphereChart → SphereChart → ℂ → ℂ} {E : ℝ≥0∞},
    Continuous h → SphericallyUniformly l H h → E < ⊤ →
    (∀ᶠ i in l, Continuous (H i) ∧
      (∀ c d, HasWeakGradientOn (chartMapDomain (H i) c d) (chartMap (H i) c d)
        (dx i c d) (dy i c d)) ∧ sphericalDirichletEnergy (H i) (dx i) (dy i) ≤ E) →
    ∀ (c d : SphereChart) (U : Set ℂ), IsOpen U → IsCompact (closure U) →
    closure U ⊆ chartMapDomain h c d →
    (∀ᶠ i in l, closure U ⊆ chartMapDomain (H i) c d) ∧
    TendstoUniformlyOn (fun i => chartMap (H i) c d) (chartMap h c d) l (closure U) ∧
    (∃ C : ℝ≥0, ∀ᶠ i in l, eLpNorm (dx i c d) 2 (planeArea.restrict U) ≤ C ∧
      eLpNorm (dy i c d) 2 (planeArea.restrict U) ≤ C)

def weak_sphere_beltrami_limit_type : Prop :=
  ∀ {ι : Type} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {H : ι → Sphere → Sphere} {h : Sphere → Sphere}
    {dx dy : ι → SphereChart → SphereChart → ℂ → ℂ} {E : ℝ≥0∞}
    {β : ι → SphereBeltramiCoefficient} {b : SphereBeltramiCoefficient} {k : ℝ},
    Continuous h → SphericallyUniformly l H h → E < ⊤ →
    (∀ᶠ i in l, Continuous (H i) ∧
      (∀ c d, HasWeakGradientOn (chartMapDomain (H i) c d) (chartMap (H i) c d)
        (dx i c d) (dy i c d)) ∧ sphericalDirichletEnergy (H i) (dx i) (dy i) ≤ E ∧
      ∀ c d, ∀ᵐ z ∂planeArea.restrict (chartMapDomain (H i) c d),
        wirtingerBar (dx i c d z) (dy i c d z) =
          beltramiInChart c (β i) z * wirtinger (dx i c d z) (dy i c d z)) →
    k < 1 → (∀ i, IsMeasurableBeltrami (β i)) → IsMeasurableBeltrami b →
    (∀ i, BeltramiBound (β i) k) → BeltramiBound b k →
    TendstoInMeasure sphericalArea (fun i p => β i (D12Complex.finiteCoordinate p)) l
      (fun p => b (D12Complex.finiteCoordinate p)) →
    ∀ c d, SolvesBeltramiOn (chartMapDomain h c d) (chartMap h c d) (beltramiInChart c b)

end Specs.YeChenExp.WeakPass
