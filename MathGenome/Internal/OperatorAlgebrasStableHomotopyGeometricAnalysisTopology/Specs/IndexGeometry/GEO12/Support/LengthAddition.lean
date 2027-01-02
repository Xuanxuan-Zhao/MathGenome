import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

noncomputable section
open scoped Manifold ContDiff
open Set IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow

namespace IndexGeometry.GEO12.LengthAddition
variable {M : Manifold}

abbrev Addition (M : Manifold) := ℝ → (y : M) → Tangent M y → M
abbrev Logarithm (M : Manifold) := ℝ → (y : M) → M → Tangent M y

def inFrame (a y : M) (u : Model M) : Tangent M y :=
  ∑ i, u i • coordField a i y

def gamma (h : RiemannianMetric M) (a y : M) (u : Model M) : Model M :=
  fun k => ∑ i, (∑ j, components a y (nabla h (coordField a i) (coordField a j) y) k *
    u j) * u i

def RadialJet (h : RiemannianMetric M) (y : M) (w : Tangent M y) (c : ℝ → M) : Prop :=
  ∀ a : M, y ∈ (extChartAt M.model a).source →
    let f := extChartAt M.model a ∘ c
    HasDerivAt f (components a y w) 0 ∧
    HasDerivAt (deriv f) (-(gamma h a y (components a y w))) 0

/-- The squared radius is measured in the fixed terminal metric.
Time is forward metric time. Smoothness is relative only in time. -/
structure AdditionData (g : ℝ → RiemannianMetric M) (t₀ : ℝ)
    (A : Addition M) (B : Logarithm M) (ρ : ℝ) : Prop where
  positive : 0 < ρ
  zero : ∀ s ∈ Icc 0 t₀, ∀ y, A s y 0 = y
  jet : ∀ s ∈ Icc 0 t₀, ∀ y w, RadialJet (g s) y w (fun q : ℝ => A s y (q • w))
  smooth : ∀ s ∈ Icc 0 t₀, ∀ a y : M, y ∈ (extChartAt M.model a).source →
    ∀ u, (g t₀).g y (inFrame a y u) (inFrame a y u) < ρ →
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (M.model.prod 𝓘(ℝ, Model M))) M.model ∞
      (fun p : ℝ × M × Model M => A p.1 p.2.1 (inFrame a p.2.1 p.2.2))
      (Icc 0 t₀ ×ˢ univ) (s,y,u)
  left : ∀ s ∈ Icc 0 t₀, ∀ y v, (g t₀).g y v v < ρ → B s y (A s y v) = v
  diagonal : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∀ s ∈ Icc 0 t₀, ∀ y ∈ U, ∀ z ∈ U,
      (g t₀).g y (B s y z) (B s y z) < ρ ∧
      A s y (B s y z) = z ∧ B s y y = 0 ∧
      ∀ a : M, y ∈ (extChartAt M.model a).source →
        ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (M.model.prod M.model)) 𝓘(ℝ, Model M) ∞
          (fun p : ℝ × M × M => components a p.2.1 (B p.1 p.2.1 p.2.2))
          (Icc 0 t₀ ×ˢ univ) (s,y,z)

end IndexGeometry.GEO12.LengthAddition

namespace Specs.IndexGeometry.GEO12.LengthAddition
open _root_.IndexGeometry.GEO12.LengthAddition

def existence : Prop :=
  ∀ {M : Manifold} {g : ℝ → RiemannianMetric M} {T t₀ : ℝ},
    Closed M → IsFlow g (Ico 0 T) → 0 ≤ t₀ → t₀ < T →
    ∃ A B ρ, AdditionData g t₀ A B ρ

end Specs.IndexGeometry.GEO12.LengthAddition
