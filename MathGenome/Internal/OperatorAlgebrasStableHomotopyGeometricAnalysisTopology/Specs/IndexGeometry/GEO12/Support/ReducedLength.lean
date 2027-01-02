import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section
open scoped Manifold Topology
open MeasureTheory Filter
namespace IndexGeometry.GEO12.ReducedLength
open Geometry RicciFlow
variable {M : Manifold}

/-- Ordinary evaluation points for a flow on [0,T). -/
def RegularDomain (T t₀ : ℝ) (p : M) (t : ℝ) (x : M) : Prop :=
  0 ≤ t ∧ t < t₀ ∧ t₀ < T ∧ x ∈ connectedComponent p

/-- Absolute continuity in coordinates on every closed subinterval
whose image stays in one chart. -/
def CurveAC (c : ℝ → M) (I : Set ℝ) : Prop :=
  ContinuousOn c I ∧ ∀ (a : M) (u v : ℝ), Set.uIcc u v ⊆ I →
    Set.MapsTo c (Set.uIcc u v) (extChartAt M.model a).source →
    AbsolutelyContinuousOnInterval (fun r => extChartAt M.model a (c r)) u v

def speedSq (h : RiemannianMetric M) (c : ℝ → M) (I : Set ℝ) (s : ℝ) : ℝ :=
  h.g (c s) (velocity c I s) (velocity c I s)

variable (g : ℝ → RiemannianMetric M) (t₀ : ℝ)

/-- γ uses backward time σ. Test the curve r ↦ γ(r²) in the fixed
base metric, as the metrics are uniformly equivalent on a regular slab. -/
def Admissible (p : M) (t : ℝ) (x : M) (γ : ℝ → M) : Prop :=
  let τ := backwardTime t₀ t
  let J := Set.Icc 0 (Real.sqrt τ)
  let c := fun r : ℝ => γ (r ^ 2)
  γ 0 = p ∧ γ τ = x ∧ CurveAC c J ∧ IntegrableOn (speedSq (g t₀) c J) J

/-- Weighted action in σ on the regular slab [t,t₀]. -/
def action (t : ℝ) (γ : ℝ → M) : ℝ :=
  let I := Set.Icc 0 (backwardTime t₀ t)
  ∫ σ in I, Real.sqrt σ * (scalar (g (t₀ - σ)) (γ σ) +
    speedSq (g (t₀ - σ)) γ I σ)

/-- L on RegularDomain. Attainment is a separate result. -/
def leastAction (p : M) (t : ℝ) (x : M) : ℝ :=
  sInf {a : ℝ | ∃ γ, Admissible g t₀ p t x γ ∧ a = action g t₀ t γ}

/-- Ordinary ℓ on RegularDomain, totalized for use in limits. -/
def ordinary (p : M) (t : ℝ) (x : M) : ℝ :=
  leastAction g t₀ p t x / (2 * Real.sqrt (backwardTime t₀ t))

/-- Any locally uniform subsequential limit on the open strip of the
base component. Each point has a neighborhood eventually below the base times. -/
def Singular (T : ℝ) (p : M) (ℓ : ℝ → M → ℝ) : Prop :=
  ∃ b : ℕ → ℝ, (∀ i, b i ∈ Set.Ioo 0 T) ∧ StrictMono b ∧ Tendsto b atTop (𝓝 T) ∧
    TendstoLocallyUniformlyOn (fun i (z : ℝ × M) => ordinary g (b i) p z.1 z.2)
      (fun z => ℓ z.1 z.2) atTop (Set.Ioo 0 T ×ˢ connectedComponent p)

end IndexGeometry.GEO12.ReducedLength

namespace Specs.IndexGeometry.GEO12.ReducedLength
open _root_.IndexGeometry.GEO12
def RegularDomainType := {M : Manifold} → ℝ → ℝ → M → ℝ → M → Prop
def RegularDomainValue : RegularDomainType := @_root_.IndexGeometry.GEO12.ReducedLength.RegularDomain
def CurveACType := {M : Manifold} → (ℝ → M) → Set ℝ → Prop
def CurveACValue : CurveACType := @_root_.IndexGeometry.GEO12.ReducedLength.CurveAC
def speedSqType := {M : Manifold} → RiemannianMetric M → (ℝ → M) → Set ℝ → ℝ → ℝ
def speedSqValue : speedSqType := @_root_.IndexGeometry.GEO12.ReducedLength.speedSq
def AdmissibleType := {M : Manifold} → (ℝ → RiemannianMetric M) → ℝ → M → ℝ → M → (ℝ → M) → Prop
def AdmissibleValue : AdmissibleType := @_root_.IndexGeometry.GEO12.ReducedLength.Admissible
def actionType := {M : Manifold} → (ℝ → RiemannianMetric M) → ℝ → ℝ → (ℝ → M) → ℝ
def actionValue : actionType := @_root_.IndexGeometry.GEO12.ReducedLength.action
def leastActionType := {M : Manifold} → (ℝ → RiemannianMetric M) → ℝ → M → ℝ → M → ℝ
def leastActionValue : leastActionType := @_root_.IndexGeometry.GEO12.ReducedLength.leastAction
def ordinaryType := {M : Manifold} → (ℝ → RiemannianMetric M) → ℝ → M → ℝ → M → ℝ
def ordinaryValue : ordinaryType := @_root_.IndexGeometry.GEO12.ReducedLength.ordinary
def SingularType := {M : Manifold} → (ℝ → RiemannianMetric M) → ℝ → M → (ℝ → M → ℝ) → Prop
def SingularValue : SingularType := @_root_.IndexGeometry.GEO12.ReducedLength.Singular
end Specs.IndexGeometry.GEO12.ReducedLength
