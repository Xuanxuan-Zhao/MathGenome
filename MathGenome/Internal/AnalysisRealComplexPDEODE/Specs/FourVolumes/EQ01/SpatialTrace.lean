import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

noncomputable section
open Set MeasureTheory P201 P201Specs.Trace P201.SobolevScalars
open P102.Trace.Ordinary (linePoint)
open scoped ContDiff
namespace FourVolumes.EQ01.SpatialTrace.Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def realTrace : Prop := FullStatement

variable {m : ℕ} {Ω : Domain (m+1)} {h : IsBoundedLipschitzOpen Ω}

/-- Real and imaginary physical half-order data with the Euclidean product
norm. On a finite boundary this is counting ℓ² of complex endpoint values. -/
abbrev Data (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω) :=
  WithLp 2 (Hhalf Ω h × Hhalf Ω h)

def scale (z : ℂ) (g : Data Ω h) : Data Ω h :=
  WithLp.toLp 2 (z.re • g.ofLp.1 - z.im • g.ofLp.2,
    z.im • g.ofLp.1 + z.re • g.ofLp.2)

abbrev realPart (Ω : Domain (m+1)) := mapH Complex.reCLM Ω 1
abbrev imagPart (Ω : Domain (m+1)) := mapH Complex.imCLM Ω 1

def Exact (T : H ℂ Ω 1 →L[ℝ] Data Ω h) (L : Data Ω h →L[ℝ] H ℂ Ω 1) : Prop :=
  (∀ (z : ℂ) u, T (z • u) = scale z (T u)) ∧
  (∀ (z : ℂ) g, L (scale z g) = z • L g) ∧
  Function.Surjective T ∧ (∀ g, T (L g) = g) ∧
  (∀ u, T u = 0 ↔ u ∈ P201Specs.hZeroSubmodule ℂ Ω) ∧
  ∀ (u : H ℂ Ω 1) (f : P201.Space (m+1) → ℂ), ContDiff ℝ ∞ f →
    hUnderlying Ω 1 u =ᵐ[domainMeasure Ω] f →
    ∀ᵐ x ∂boundaryMeasure Ω,
      inclusion Ω h (T u).ofLp.1 x = (f x).re ∧
      inclusion Ω h (T u).ofLp.2 x = (f x).im

def complexTrace : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω),
    ∃ (T : H ℂ Ω 1 →L[ℝ] Data Ω h) (L : Data Ω h →L[ℝ] H ℂ Ω 1), Exact T L

def Affine (Ω : Domain 1) (h : IsBoundedLipschitzOpen Ω)
    (g : Hhalf Ω h) (u : H ℝ Ω 1) (a b : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo a b),
    hUnderlying Ω 1 u (linePoint t) =
      ((b - t) / (b - a)) * inclusion Ω h g (linePoint a) +
      ((t - a) / (b - a)) * inclusion Ω h g (linePoint b)

def complexEndpoint : Prop :=
  ∀ (Ω : Domain 1) (h : IsBoundedLipschitzOpen Ω),
    ∃ (n : ℕ) (a b : Fin n → ℝ)
      (T : H ℂ Ω 1 →L[ℝ] Data Ω h) (L : Data Ω h →L[ℝ] H ℂ Ω 1),
      (∀ i, a i < b i) ∧ Function.Injective (Sum.elim a b) ∧
      Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) ∧
      (Ω : Set (P201.Space 1)) = ⋃ i, linePoint '' Ioo (a i) (b i) ∧
      frontier (Ω : Set (P201.Space 1)) = ⋃ i, {linePoint (a i), linePoint (b i)} ∧
      Exact T L ∧ ∀ g : Data Ω h, ∀ i,
        Affine Ω h g.ofLp.1 (realPart Ω (L g)) (a i) (b i) ∧
        Affine Ω h g.ofLp.2 (imagPart Ω (L g)) (a i) (b i)

end FourVolumes.EQ01.SpatialTrace.Spec
