import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Mollify
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.SphereArea
import Mathlib.Topology.OpenPartialHomeomorph.Basic

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace Specs.YeChenExp.WeakCoordinates
open Base WeakData

/-- The real differential with columns specified in the basis (1, I). -/
def columns (x y v : ℂ) : ℂ := v.re • x + v.im • y

abbrev columns_type := ℂ → ℂ → ℂ → ℂ

def weak_product_type : Prop :=
  ∀ {U : Set ℂ} {u v ux uy vx vy : ℂ → ℂ},
    ContinuousOn u U → ContinuousOn v U →
    HasWeakGradientOn U u ux uy → HasWeakGradientOn U v vx vy →
    HasWeakGradientOn U (fun z => u z * v z)
      (fun z => ux z * v z + u z * vx z) (fun z => uy z * v z + u z * vy z)

def weak_source_chain_type : Prop :=
  ∀ (g : OpenPartialHomeomorph ℂ ℂ) {u dx dy : ℂ → ℂ},
    ContDiffOn ℝ ∞ g g.source → ContDiffOn ℝ ∞ g.symm g.target →
    ContinuousOn u g.target → HasWeakGradientOn g.target u dx dy →
    HasWeakGradientOn g.source (u ∘ g)
      (fun z => columns (dx (g z)) (dy (g z)) (fderiv ℝ g z 1))
      (fun z => columns (dx (g z)) (dy (g z)) (fderiv ℝ g z Complex.I))

def weak_target_chain_type : Prop :=
  ∀ {U V : Set ℂ} {h u dx dy : ℂ → ℂ},
    IsOpen V → ContDiffOn ℝ ∞ h V → MapsTo u U V →
    ContinuousOn u U → HasWeakGradientOn U u dx dy →
    HasWeakGradientOn U (h ∘ u)
      (fun z => fderiv ℝ h (u z) (dx z)) (fun z => fderiv ℝ h (u z) (dy z))

/-- Pullback by a holomorphic local diffeomorphism, for a distributional
antiholomorphic derivative given by a locally integrable density. This includes
locally bounded densities without imposing individual weak real partials. -/
def weak_dbar_pullback_type : Prop :=
  ∀ {U V : Set ℂ} {g u ν : ℂ → ℂ},
    D12Complex.HolomorphicOn U g → MapsTo g U V → (∀ z ∈ U, deriv g z ≠ 0) →
    ContinuousOn u V → HasWeakDbarOn V u ν →
    HasWeakDbarOn U (u ∘ g) (fun z => ν (g z) * starRingEnd ℂ (deriv g z))

def weak_dbar_holomorphic_mul_type : Prop :=
  ∀ {U : Set ℂ} {h u ν : ℂ → ℂ},
    D12Complex.HolomorphicOn U h → HasWeakDbarOn U u ν →
    HasWeakDbarOn U (fun z => h z * u z) (fun z => h z * ν z)

def weak_vector_transition_type : Prop :=
  ∀ {U V : Set ℂ} {g u ν : ℂ → ℂ},
    D12Complex.HolomorphicOn U g → MapsTo g U V → (∀ z ∈ U, deriv g z ≠ 0) →
    ContinuousOn u V → HasWeakDbarOn V u ν →
    HasWeakDbarOn U (fun z => u (g z) / deriv g z) (Field.pullback g ν)

def weak_sphere_vector_overlap_type : Prop :=
  ∀ (V : SphereVectorField) (ν : SphereBeltramiCoefficient),
    Continuous V.finite → HasWeakDbarOn (univ : Set ℂ) V.finite ν →
    HasWeakDbarOn ({0}ᶜ : Set ℂ) (vectorInChart .reciprocal V)
      (beltramiInChart .reciprocal ν)

/-- For a source coordinate map g and a target coordinate map h, the
transformed Beltrami coefficient is the source pullback of the original. -/
def weak_beltrami_transition_type : Prop :=
  ∀ (g : OpenPartialHomeomorph ℂ ℂ) {V : Set ℂ} {h u β : ℂ → ℂ},
    D12Complex.HolomorphicOn g.source g →
    D12Complex.HolomorphicOn g.target g.symm → (∀ z ∈ g.source, deriv g z ≠ 0) →
    D12Complex.HolomorphicOn V h → (∀ w ∈ V, deriv h w ≠ 0) →
    MapsTo u g.target V → ContinuousOn u g.target → SolvesBeltramiOn g.target u β →
    SolvesBeltramiOn g.source (h ∘ u ∘ g) (Field.pullback g β)

/-- The energy uses the spherical metric in the target coordinate.
The source Jacobian accounts for the change under conformal pullback. -/
def conformal_source_energy_type : Prop :=
  ∀ (g : OpenPartialHomeomorph ℂ ℂ) {u dx dy : ℂ → ℂ},
    D12Complex.HolomorphicOn g.source g → D12Complex.HolomorphicOn g.target g.symm →
    ∫⁻ z in g.source, ENNReal.ofReal
      ((sphericalScale (u (g z))) ^ 2 *
        (‖columns (dx (g z)) (dy (g z)) (fderiv ℝ g z 1)‖ ^ 2 +
         ‖columns (dx (g z)) (dy (g z)) (fderiv ℝ g z Complex.I)‖ ^ 2)) ∂planeArea =
    ∫⁻ w in g.target, ENNReal.ofReal
      ((sphericalScale (u w)) ^ 2 * (‖dx w‖ ^ 2 + ‖dy w‖ ^ 2)) ∂planeArea

/-- Intrinsic spherical differential norm, on the overlap of the
finite and reciprocal charts in both source and target. -/
def spherical_energy_overlap_type : Prop :=
  ∀ z w p q : ℂ, z ≠ 0 → w ≠ 0 →
    sphericalHilbertSchmidtSq z⁻¹ w⁻¹
      (reciprocalDerivative w * (p * reciprocalDerivative z⁻¹))
      (reciprocalDerivative w * (q * starRingEnd ℂ (reciprocalDerivative z⁻¹))) =
    sphericalHilbertSchmidtSq z w p q

end Specs.YeChenExp.WeakCoordinates
