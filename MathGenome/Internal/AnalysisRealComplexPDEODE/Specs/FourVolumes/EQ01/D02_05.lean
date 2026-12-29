import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.GlobalH2

noncomputable section
open P201
open scoped NNReal
namespace FourVolumes.EQ01.D02_05.Spec

variable {n : ℕ}

/-- The part in real L², writing out Av = jf on all Dirichlet tests. -/
def dirichletDomain (Ω : Domain n) (A : Space n → Space n →L[ℝ] Space n) :
    Set (Lp ℝ Ω 2) :=
  {x | ∃ u : H10 ℝ Ω, hZeroUnderlying Ω u = x ∧
    ∃ f : Lp ℝ Ω 2, ∀ w : H10 ℝ Ω,
      (∫ y in Ω, inner ℝ (A y (hGradient u.val y)) (hGradient w.val y)) =
        ∫ y in Ω, f y * hZeroUnderlying Ω w y}

def identityField (n : ℕ) (_ : Space n) := ContinuousLinearMap.id ℝ (Space n)

def arbitraryOpen : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ Ω : Domain n,
    dirichletDomain Ω (identityField n) =
      {x | (∃ u : H10 ℝ Ω, hZeroUnderlying Ω u = x) ∧
        ∃ f : Lp ℝ Ω 2, -distributionLaplacian (regularDistribution Ω x) =
          regularDistribution Ω f}

def regularBoundary : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)),
    Bornology.IsBounded (Ω : Set (Space (m+1))) → HasC11Boundary Ω →
    ∀ (M L : ℝ≥0) (θ : ℝ), 0 < θ →
    ∀ A : Space (m+1) → Space (m+1) →L[ℝ] Space (m+1),
      P201Specs.InteriorH2.CoefficientBounds Ω A M L θ →
      P201Specs.BoundaryH2.SymmetricOn Ω A →
      dirichletDomain Ω A =
        Set.range (hUnderlying (𝕜 := ℝ) Ω 2) ∩ Set.range (hZeroUnderlying (𝕜 := ℝ) Ω)

def lipschitzFailure : Prop :=
  ∃ Ω : Domain 2, IsBoundedLipschitzOpen Ω ∧ IsConnected (Ω : Set (Space 2)) ∧
    ∃ x ∈ dirichletDomain Ω (identityField 2), x ∉ Set.range (hUnderlying (𝕜 := ℝ) Ω 2)

/-- Real and imaginary parts of a complex pivot vector. -/
def components {Ω : Domain n} (x : Lp ℂ Ω 2) (a b : Lp ℝ Ω 2) : Prop :=
  (∀ᵐ y ∂domainMeasure Ω, (x y).re = a y) ∧
  (∀ᵐ y ∂domainMeasure Ω, (x y).im = b y)

def energy {Ω : Domain n} (A : Space n → Space n →L[ℝ] Space n)
    (u w : H10 ℝ Ω) : ℝ :=
  ∫ y in Ω, inner ℝ (A y (hGradient u.val y)) (hGradient w.val y)

def load {Ω : Domain n} (f : Lp ℝ Ω 2) (w : H10 ℝ Ω) : ℝ :=
  ∫ y in Ω, f y * hZeroUnderlying Ω w y

/-- The linear-first form and pivot pairing evaluated at u + i v, a + i b.
The tests range over the entire complex Dirichlet space. -/
def complexDomain (Ω : Domain n) (A : Space n → Space n →L[ℝ] Space n) :
    Set (Lp ℂ Ω 2) :=
  {x | ∃ z : H10 ℂ Ω, hZeroUnderlying Ω z = x ∧
    ∃ (u v : H10 ℝ Ω), components x (hZeroUnderlying Ω u) (hZeroUnderlying Ω v) ∧
    ∃ (F : Lp ℂ Ω 2) (f g : Lp ℝ Ω 2), components F f g ∧
    ∀ w : H10 ℂ Ω, ∀ a b : H10 ℝ Ω,
      components (hZeroUnderlying Ω w) (hZeroUnderlying Ω a) (hZeroUnderlying Ω b) →
      Complex.mk (energy A u a + energy A v b) (energy A v a - energy A u b) =
      Complex.mk (load f a + load g b) (load g a - load f b)}

def arbitraryOpenComplex : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ Ω : Domain n,
    complexDomain Ω (identityField n) =
      {x | (∃ u : H10 ℂ Ω, hZeroUnderlying Ω u = x) ∧
        ∃ f : Lp ℂ Ω 2, -distributionLaplacian (regularDistribution Ω x) =
          regularDistribution Ω f}

def regularBoundaryComplex : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)),
    Bornology.IsBounded (Ω : Set (Space (m+1))) → HasC11Boundary Ω →
    ∀ (M L : ℝ≥0) (θ : ℝ), 0 < θ →
    ∀ A : Space (m+1) → Space (m+1) →L[ℝ] Space (m+1),
      P201Specs.InteriorH2.CoefficientBounds Ω A M L θ →
      P201Specs.BoundaryH2.SymmetricOn Ω A →
      complexDomain Ω A =
        Set.range (hUnderlying (𝕜 := ℂ) Ω 2) ∩ Set.range (hZeroUnderlying (𝕜 := ℂ) Ω)

end FourVolumes.EQ01.D02_05.Spec
