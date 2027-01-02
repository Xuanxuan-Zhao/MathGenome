import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.SecondTraceFlat
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NeumannUpgrade

noncomputable section
open MeasureTheory Set TopologicalSpace ExpandedFA.Sobolev ExpandedFA.Distributions
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
open scoped ENNReal ContDiff

namespace IndexGeometry.GEO12.Neumann.Localization

abbrev n : Fin (3+1) := 0
def Ω (b : Bool) : Opens X := if b then HalfSpace.upper n else ⊤
abbrev ν (b : Bool) := volume.restrict (Ω b : Set X)
abbrev S (D : Opens X) (k : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] := SpaceValue ℝ 4 D k q
abbrev hidx (j k : I) :=
  ExpandedFA.PartIV.SecondTraceFlat.derivativePartIndex j (HalfSpace.coordinateIndex k)

def row (f : X → X) (x : X) (i : I) : X :=
  fun j => fderiv ℝ f x (coordinateVector j) i

def pairing (g : Cometric) (x v w : X) :=
  density g x * (∑ i, ∑ j, g i j x * v i * w j)

structure Bounds (f : X → X) (D : Set X) (B : ℝ) : Prop where
  bounded : Bornology.IsBounded D
  reg : ContDiffOn ℝ 2 f D
  lip : LipschitzOnWith B.toNNReal f D
  first : ∀ x ∈ D, ‖fderiv ℝ f x‖ ≤ B
  second : ∀ x ∈ D, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B

structure Patch (b : Bool) (g : Cometric) (δ B : ℝ) (χ : X → ℝ) (U : Set X)
    (Φ : OpenPartialHomeomorph X X) : Prop where
  one_le : 1 ≤ B
  forward : Bounds Φ Φ.source B
  inverse : Bounds Φ.symm Φ.target B
  side : ∀ x ∈ Φ.source, x ∈ (ball : Set X) ↔ Φ x ∈ Ω b
  isOpen : IsOpen U
  subset : U ⊆ Φ.source
  cutoff : ∀ x ∈ U, χ (Φ x) = 1
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  support : tsupport χ ⊆ Φ.target
  even_deriv : ∀ y : X, y n = 0 → fderiv ℝ χ y (coordinateVector n) = 0
  coeff : ∀ x ∈ Φ.source ∩ (ball : Set X), ∀ i j, |density g x * g i j x| ≤ B
  close : ∀ x ∈ Φ.source ∩ (ball : Set X), ∀ i j,
    |pairing g x (row Φ x i) (row Φ x j) - (if i = j then 1 else 0)| ≤ δ
  flux : b = true → ∃ d : I → X → ℝ,
    (∀ i, ContDiffOn ℝ 1 (d i) Φ.source) ∧
    (∀ i, ∀ x ∈ Φ.source, |d i x| ≤ B ∧ ‖fderiv ℝ (d i) x‖ ≤ B) ∧
    ∀ x ∈ Φ.source ∩ frontier (ball : Set X), ∀ i k,
      d i x * pairing g x (row Φ x k) x = if k = n then x i else 0

def Localized (b : Bool) (χ : X → ℝ) (Φ : OpenPartialHomeomorph X X)
    (z : S ball 2 2) (u : S (Ω b) 2 2) : Prop :=
  ∀ᵐ y ∂ν b, u.val (zeroIndex 4 2) y =
    Φ.target.indicator (fun t => χ t * z.val (zeroIndex 4 2) (Φ.symm t)) y

def UniformCharts : Prop :=
  ∀ (lam K δ : ℝ), 0 < lam → 0 < K → 0 < δ →
  ∀ a ∈ closedBall, ∀ m : I → I → ℝ, (∀ i j, m i j = m j i) →
    (∀ i j, |m i j| ≤ K) →
    (∀ ξ : X, lam * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, m i j * ξ i * ξ j) →
    ∀ b : Bool, (b = true ↔ a ∉ (ball : Set X)) →
    ∃ (O : Set (I → I → ℝ)) (U : Set X) (B : ℝ) (χ : X → ℝ),
      IsOpen O ∧ m ∈ O ∧ IsOpen U ∧ a ∈ U ∧ 1 ≤ B ∧
      ∀ g : Cometric, MetricBounds g lam K → (fun i j => g i j a) ∈ O →
        ∃ Φ, Patch b g δ B χ U Φ

end IndexGeometry.GEO12.Neumann.Localization
