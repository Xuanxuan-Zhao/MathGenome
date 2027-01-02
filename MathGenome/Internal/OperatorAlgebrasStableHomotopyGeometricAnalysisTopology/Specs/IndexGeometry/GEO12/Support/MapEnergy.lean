import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry

noncomputable section
open scoped Manifold ContDiff ENNReal
open MeasureTheory
namespace IndexGeometry.GEO12.MapEnergy
open Geometry
variable {M N : Manifold}

abbrev Along (u : M → N) := ∀ x, Tangent N (u x)

def differential (u : M → N) (x : M) : Tangent M x →L[ℝ] Tangent N (u x) :=
  mfderiv M.model N.model u x

/-- In the target chart at u(x), differentiate the components of V and
add the target connection on the field with frozen components. -/
def pullbackDerivative (h : RiemannianMetric N) (u : M → N) (V : Along u)
    (x : M) (v : Tangent M x) : Tangent N (u x) :=
  let a := u x
  let c : M → Model N := fun y => components a (u y) (V y)
  (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) a).inverse
    (mfderiv M.model 𝓘(ℝ, Model N) c x v) +
    leviCivita h (extend a (V x)) a (differential u x v)

variable (g : RiemannianMetric M) (h : RiemannianMetric N) (u : M → N)

def mapHessian (x : M) (v w : Tangent M x) : Tangent N (u x) :=
  let W := extend x w
  pullbackDerivative h u (fun y => differential u y (W y)) x v -
    differential u x (leviCivita g W x v)

def tension : Along u := fun x =>
  ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j • mapHessian g h u x (basis x i) (basis x j)

def energyDensity (x : M) : ℝ :=
  (hilbertSchmidt g x (fun v w => h.g (u x) v w) (differential u x)) ^ 2 / 2

/-- Integrate a nonnegative density specified on coordinate frames.
Use Borel regions, including univ for the full integral. -/
def integrateDensity (P : ChartPartition M) (U : Set M)
    (ρ : ∀ x : M, (Fin M.dim → Tangent M x) → ℝ) : ℝ≥0∞ :=
  ∑' i : P.indices,
    let a := P.center i
    let e := extChartAt M.model a
    ∫⁻ z in e '' (P.piece i ∩ U), ENNReal.ofReal (ρ (e.symm z) (chartFrame a (e.symm z)))

def jacobianDensity (x : M) (b : Fin M.dim → Tangent M x) : ℝ :=
  Real.sqrt (Matrix.of fun i j =>
    h.g (u x) (differential u x (b i)) (differential u x (b j))).det

def energyIntegral (P : ChartPartition M) (U : Set M) : ℝ≥0∞ :=
  integrateDensity P U fun x b =>
    energyDensity g h u x * Real.sqrt (Matrix.of fun i j => g.g x (b i) (b j)).det

def energy (P : ChartPartition M) (U : Set M)
    (_finite : energyIntegral g h u P U ≠ ⊤) : ℝ :=
  (energyIntegral g h u P U).toReal

def parametricArea (P : ChartPartition M) (U : Set M) : ℝ≥0∞ :=
  integrateDensity P U (jacobianDensity h u)

def harmonic : Prop := Smooth M N u ∧ ∀ x, tension g h u x = 0

def heatFlow (I : Set ℝ) (F : ℝ → M → N) : Prop :=
  ContMDiffOn ((𝓘(ℝ, ℝ)).prod M.model) N.model ∞
    (fun p : ℝ × M => F p.1 p.2) (I ×ˢ Set.univ) ∧
  ∀ t ∈ I, ∀ x : M, velocity (fun s => F s x) I t = tension g h (F t) x

def weaklyConformal : Prop :=
  ∀ x : M, ∃ r : ℝ, 0 ≤ r ∧ ∀ v w : Tangent M x,
    h.g (u x) (differential u x v) (differential u x w) = r * g.g x v w

def inducedGram (x : M) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  Matrix.of fun i j =>
    h.g (u x) (differential u x (basis x i)) (differential u x (basis x j))

/-- For immersions, remove the projection onto the image of du. -/
def normalPart (x : M) (z : Tangent N (u x)) : Tangent N (u x) :=
  let Y := fun i => differential u x (basis x i)
  z - ∑ i, ∑ j, ((inducedGram h u x)⁻¹ i j * h.g (u x) z (Y j)) • Y i

/-- Unnormalized trace of the normal second fundamental form for an immersion.
The normal projection kills derivatives of the source frame. -/
def meanCurvatureVector : Along u := fun x =>
  ∑ i, ∑ j, (inducedGram h u x)⁻¹ i j • normalPart h u x
    (pullbackDerivative h u (fun y => differential u y (coordField x j y)) x (basis x i))

def minimalImmersion : Prop :=
  Immersion M N u ∧ ∀ x, meanCurvatureVector h u x = 0

end IndexGeometry.GEO12.MapEnergy

namespace Specs.IndexGeometry.GEO12.MapEnergy
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.MapEnergy _root_.IndexGeometry.GEO12.Geometry

def differentialType := {M N : Manifold} →
  (u : M → N) → (x : M) → Tangent M x →L[ℝ] Tangent N (u x)
def differentialValue : differentialType := @differential

def pullbackDerivativeType := {M N : Manifold} →
  RiemannianMetric N → (u : M → N) → Along u → (x : M) → Tangent M x → Tangent N (u x)
def pullbackDerivativeValue : pullbackDerivativeType := @pullbackDerivative

def mapHessianType := {M N : Manifold} →
  RiemannianMetric M → RiemannianMetric N → (u : M → N) → (x : M) → Tangent M x → Tangent M x → Tangent N (u x)
def mapHessianValue : mapHessianType := @mapHessian

def tensionType := {M N : Manifold} →
  RiemannianMetric M → RiemannianMetric N → (u : M → N) → Along u
def tensionValue : tensionType := @tension

def energyDensityType := {M N : Manifold} →
  RiemannianMetric M → RiemannianMetric N → (u : M → N) → M → ℝ
def energyDensityValue : energyDensityType := @energyDensity

def jacobianDensityType := {M N : Manifold} →
  RiemannianMetric N → (u : M → N) → (x : M) → (Fin M.dim → Tangent M x) → ℝ
def jacobianDensityValue : jacobianDensityType := @jacobianDensity

def energyIntegralType := {M N : Manifold} →
  RiemannianMetric M → RiemannianMetric N → (u : M → N) → ChartPartition M → Set M → ℝ≥0∞
def energyIntegralValue : energyIntegralType := @energyIntegral

def energyType := {M N : Manifold} →
  (g : RiemannianMetric M) → (h : RiemannianMetric N) → (u : M → N) → 
  (P : ChartPartition M) → (U : Set M) → energyIntegral g h u P U ≠ ⊤ → ℝ
def energyValue : energyType := @energy

def parametricAreaType := {M N : Manifold} →
  RiemannianMetric N → (u : M → N) → ChartPartition M → Set M → ℝ≥0∞
def parametricAreaValue : parametricAreaType := @parametricArea

def harmonicType := {M N : Manifold} →
  RiemannianMetric M → RiemannianMetric N → (u : M → N) → Prop
def harmonicValue : harmonicType := @harmonic

def heatFlowType := {M N : Manifold} →
  RiemannianMetric M → RiemannianMetric N → Set ℝ → (ℝ → M → N) → Prop
def heatFlowValue : heatFlowType := @heatFlow

def weaklyConformalType := {M N : Manifold} →
  RiemannianMetric M → RiemannianMetric N → (u : M → N) → Prop
def weaklyConformalValue : weaklyConformalType := @weaklyConformal

def meanCurvatureVectorType := {M N : Manifold} →
  RiemannianMetric N → (u : M → N) → Along u
def meanCurvatureVectorValue : meanCurvatureVectorType := @meanCurvatureVector

def minimalImmersionType := {M N : Manifold} →
  RiemannianMetric N → (u : M → N) → Prop
def minimalImmersionValue : minimalImmersionType := @minimalImmersion

end Specs.IndexGeometry.GEO12.MapEnergy
