import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch13.BoundaryMaximum
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch13.HarmonicRemovable
import Mathlib.Topology.UniformSpace.UniformConvergence

open D12Complex Filter Metric Set

namespace Specs.YeChenExp.Harmonic

def log_norm_harmonic_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), HolomorphicOn U f →
    HarmonicOn (U ∩ {z | f z ≠ 0}) (fun z => Real.log ‖f z‖)

def harmonic_pullback_type : Prop :=
  ∀ (U V : Set ℂ) (u : ℂ → ℝ) (f : ℂ → ℂ),
    HarmonicOn U u → HolomorphicOn V f → MapsTo f V U →
    HarmonicOn V (u ∘ f)

def harmonic_mean_value_type : Prop :=
  ∀ (U : Set ℂ) (u : ℂ → ℝ), HarmonicOn U u →
    ∀ (a : ℂ) (r : ℝ), 0 < r → closedBall a r ⊆ U →
      Real.circleAverage u a r = u a

def harmonic_maximum_type : Prop :=
  ∀ (U : Set ℂ) (u : ℂ → ℝ), IsDomain U → HarmonicOn U u →
    ∀ a ∈ U, (∀ z ∈ U, u z ≤ u a) → ∀ z ∈ U, u z = u a

def harmonic_minimum_type : Prop :=
  ∀ (U : Set ℂ) (u : ℂ → ℝ), IsDomain U → HarmonicOn U u →
    ∀ a ∈ U, (∀ z ∈ U, u a ≤ u z) → ∀ z ∈ U, u z = u a

def harmonic_boundary_maximum_type : Prop :=
  ∀ (U : Set ℂ) (u : ℂ → ℝ) (M : ℝ), Bornology.IsBounded U → HarmonicOn U u →
    BoundaryLimsupLE U u M → ∀ z ∈ U, u z ≤ M

def harmonic_boundary_minimum_type : Prop :=
  ∀ (U : Set ℂ) (u : ℂ → ℝ) (m : ℝ), Bornology.IsBounded U → HarmonicOn U u →
    BoundaryLiminfGE U u m → ∀ z ∈ U, m ≤ u z

def harmonic_removable_type : Prop :=
  ∀ (a : ℂ) (R : ℝ) (u : ℂ → ℝ), 0 < R →
    HarmonicOn (ball a R \ {a}) u →
    (∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∃ M : ℝ, ∀ z ∈ ball a r \ {a}, |u z| ≤ M) →
    ∃ v : ℂ → ℝ, HarmonicOn (ball a R) v ∧ EqOn v u (ball a R \ {a}) ∧
      ∀ w : ℂ → ℝ, HarmonicOn (ball a R) w →
        EqOn w u (ball a R \ {a}) → EqOn w v (ball a R)

/-- A locally uniform limit is harmonic and the first real derivatives converge
locally uniformly in operator norm. The members of the family may be harmonic
on varying domains, provided each point has a fixed neighborhood where they are
eventually harmonic. -/
def harmonic_derivative_convergence_type.{v} : Prop :=
  ∀ {ι : Type v} (l : Filter ι) [l.NeBot] (U : Set ℂ) (u : ι → ℂ → ℝ) (h : ℂ → ℝ),
    IsOpen U →
    (∀ a ∈ U, ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, HarmonicOn (ball a r) (u i)) →
    TendstoLocallyUniformlyOn u h l U →
    HarmonicOn U h ∧
      TendstoLocallyUniformlyOn (fun i => fderiv ℝ (u i)) (fderiv ℝ h) l U

end Specs.YeChenExp.Harmonic
