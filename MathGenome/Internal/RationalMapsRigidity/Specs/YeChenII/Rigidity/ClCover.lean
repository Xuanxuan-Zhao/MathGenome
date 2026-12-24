import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClCurve

open Set Function Topology
open scoped Topology

namespace YeChenII.ClCoverSpec

open ClCurveSpec

def branchValues (s : Roots) : Set DiskSpec.S :=
  range (fun i => DiskSpec.sphereFinite (s i))

abbrev branchValues_type := Roots → Set DiskSpec.S

def compact_type : Prop := ∀ s : Roots, CompactSpace (Curve s)

def hausdorff_type : Prop := ∀ s : Roots, T2Space (Curve s)

def secondCountable_type : Prop := ∀ s : Roots, SecondCountableTopology (Curve s)

def connected_type : Prop := ∀ s : Roots, ConnectedSpace (Curve s)

def projection_continuous_type : Prop := ∀ s : Roots, Continuous (projection s)

def projection_open_type : Prop := ∀ s : Roots, IsOpenMap (projection s)

def projection_surjective_type : Prop := ∀ s : Roots, Surjective (projection s)

def projection_holomorphic_type : Prop :=
  ∀ (s : Roots) (c : Chart s),
    DiskSpec.PlaneSphereHolomorphicOn c.chart.target (projection s ∘ c.chart.symm)

def involution_involutive_type : Prop := ∀ s : Roots, Involutive (involution s)

def involution_holomorphic_type : Prop := ∀ s : Roots, holomorphicOn univ (involution s)

def projection_fiber_type : Prop :=
  ∀ (s : Roots) (x : Curve s), projection s ⁻¹' {projection s x} = {x, involution s x}

def involution_fixed_type : Prop :=
  ∀ (s : Roots) (x : Curve s), involution s x = x ↔ projection s x ∈ branchValues s

def infinity_fiber_type : Prop :=
  ∀ s : Roots, ∃ (p m : ReciprocalPatch s),
    p.val = (0, 1) ∧ m.val = (0, -1) ∧ reciprocalInclusion s p ≠ reciprocalInclusion s m ∧
    projection s ⁻¹' {DiskSpec.sphereInfty} =
      {reciprocalInclusion s p, reciprocalInclusion s m}

/-- Here the coordinate of the image is the affine coordinate for a finite
regular value and the reciprocal coordinate at infinity. -/
def regular_chart_type : Prop :=
  ∀ (s : Roots) (x : Curve s), projection s x ∉ branchValues s →
    ∃ c : Chart s, x ∈ c.chart.source ∧
      ((c.kind = .finite ∧ projection s x ≠ DiskSpec.sphereInfty ∧
        EqOn (projection s) (DiskSpec.finiteChart.symm ∘ c.chart) c.chart.source) ∨
       (c.kind = .reciprocal ∧ projection s x = DiskSpec.sphereInfty ∧
        EqOn (projection s) (DiskSpec.infinityChart.symm ∘ c.chart) c.chart.source))

/-- The base coordinate at a root is the local biholomorphism given by Q.
In that coordinate the map in the source coordinate w is exactly w ↦ w². -/
def branch_chart_type : Prop :=
  ∀ (s : Roots) (x : Curve s) (i : Fin 4), projection s x = DiskSpec.sphereFinite (s i) →
    ∃ (c : Chart s) (e : OpenPartialHomeomorph ℂ ℂ),
      c.kind = .branch ∧ x ∈ c.chart.source ∧ c.chart x = 0 ∧
      s i ∈ e.source ∧ EqOn e (quartic s) e.source ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      ∀ ⦃y⦄, y ∈ c.chart.source → DiskSpec.finiteChart (projection s y) ∈ e.source ∧
        e (DiskSpec.finiteChart (projection s y)) = c.chart y ^ 2

/-- Off the branch values a neighbourhood is evenly covered by two sheets. -/
def double_cover_type : Prop :=
  ∀ (s : Roots) (y : DiskSpec.S), y ∉ branchValues s →
    ∃ e₁ e₂ : OpenPartialHomeomorph (Curve s) DiskSpec.S,
      y ∈ e₁.target ∧ e₁.target = e₂.target ∧
      e₁.target ⊆ (branchValues s)ᶜ ∧ Disjoint e₁.source e₂.source ∧
      projection s ⁻¹' e₁.target = e₁.source ∪ e₂.source ∧
      EqOn e₁ (projection s) e₁.source ∧ EqOn e₂ (projection s) e₂.source

def omega_holomorphic_nonzero_type : Prop :=
  ∀ (s : Roots) (c : Chart s),
    AnalyticOnNhd ℂ (omega c) c.chart.target ∧ ∀ u ∈ c.chart.target, omega c u ≠ 0

def involution_pull_omega_type : Prop :=
  ∀ (s : Roots) (c d : Chart s),
    EqOn (pullCoefficient (d.chart ∘ involution s ∘ c.chart.symm) (omega d))
      (fun u => -omega c u) (c.chart.target ∩ c.chart.symm ⁻¹' (involution s ⁻¹' d.chart.source))

/-- In the reciprocal coordinate the base coefficient is 1 / reciprocalQuartic.
The identity without denominators holds also at ramification points. Where
the denominator is nonzero the quotient is the ordinary pullback coefficient. -/
def omega_square_type : Prop :=
  ∀ (s : Roots) (c : Chart s) (u : ℂ), u ∈ c.chart.target →
    let z := fun a => (coordinates s c.kind (c.chart.symm a)).1
    let P := match c.kind with
      | .finite | .branch => quartic s
      | .reciprocal => reciprocalQuartic s
    deriv z u ^ 2 = P (z u) * omega c u ^ 2

/-- The coefficient in the reciprocal base coordinate is the transform of dz²/Q. -/
def quadratic_reciprocal_type : Prop :=
  ∀ (s : Roots) (t : ℂ), t ≠ 0 →
    (1 / quartic s t⁻¹) * deriv (fun z : ℂ => z⁻¹) t ^ 2 =
      1 / reciprocalQuartic s t

/-- The ordinary pullback off the poles and its holomorphic extension at the
ramification points, in the charts of the given curve. -/
def omega_square_pullback_type : Prop :=
  ∀ (s : Roots) (c : Chart s) (u : ℂ), u ∈ c.chart.target →
    let a := match c.kind with
      | .finite | .branch => DiskSpec.finiteChart
      | .reciprocal => DiskSpec.infinityChart
    let g : ℂ → ℂ := a ∘ projection s ∘ c.chart.symm
    let P := match c.kind with
      | .finite | .branch => quartic s
      | .reciprocal => reciprocalQuartic s
    (P (g u) ≠ 0 → omega c u ^ 2 = (1 / P (g u)) * deriv g u ^ 2) ∧
    (c.kind = .branch → omega c u ^ 2 = (2 / deriv (quartic s) (g u)) ^ 2)

end YeChenII.ClCoverSpec
