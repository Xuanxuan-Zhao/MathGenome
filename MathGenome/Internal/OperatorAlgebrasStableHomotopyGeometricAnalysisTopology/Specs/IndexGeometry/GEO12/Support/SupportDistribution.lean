import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace IndexGeometry.GEO12.SupportDistribution
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Domain (m n : ℕ) := V m × V n
abbrev MetricField (m n : ℕ) := Domain m n → Matrix (Fin n) (Fin n) ℝ
variable {m n : ℕ} (U : Set (Domain m n)) (g : MetricField m n)

def Regular : Prop :=
  IsOpen U ∧ (∀ z ∈ U, (g z).PosDef) ∧
  ∀ i j, ContDiffOn ℝ ∞ (fun z => g z i j) U

def density (z : Domain m n) := Real.sqrt (g z).det

def e (i : Fin n) : V n := Pi.single i 1
def dx (f : V n → ℝ) (x : V n) (i : Fin n) := fderiv ℝ f x (e i)
def slice (u : Domain m n → ℝ) (t : V m) (x : V n) := u (t,x)

def gamma (z : Domain m n) (k i j : Fin n) :=
  let d := fun a b => dx (fun x => g (z.1,x) a b) z.2
  (∑ l, (g z)⁻¹ k l * (d j l i + d i l j - d i j l)) / 2

def traceHess (f : V n → ℝ) (z : Domain m n) :=
  ∑ i, ∑ j, (g z)⁻¹ i j * (dx (fun x => dx f x j) z.2 i -
    ∑ k, gamma g z k i j * dx f z.2 k)

def pairing (u φ : Domain m n → ℝ) (z : Domain m n) :=
  ∑ i, ∑ j, (g z)⁻¹ i j * dx (slice u z.1) z.2 i * dx (slice φ z.1) z.2 j

def touches (u : Domain m n → ℝ) (z : Domain m n) (f : V n → ℝ) :=
  f z.2 = u z ∧ ∀ᶠ x in 𝓝 z.2, slice u z.1 x ≤ f x

def supports (u b : Domain m n → ℝ) : Prop :=
  (∀ z ∈ U, ∃ W ∈ 𝓝 z, ∃ C : ℝ, ∀ w ∈ W ∩ U,
    ∃ f : V n → ℝ, touches u w f ∧ ∀ᶠ x in 𝓝 w.2,
      ContDiffAt ℝ ∞ f x ∧ ∀ i j, |dx (fun y => dx f y j) x i| ≤ C) ∧
  ∀ᵐ z ∂volume.restrict U, ∃ f : V n → ℝ,
    touches u z f ∧ ContDiffAt ℝ ∞ f z.2 ∧ traceHess g f z ≤ b z

def test (φ : Domain m n → ℝ) :=
  HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ LocallyLipschitzOn U φ

def speed (z : Domain m n) (v : V n) :=
  Real.sqrt (∑ i, ∑ j, g z i j * v i * v j)

/-- Uniform angular probability by radial projection of the metric ball. -/
def angular (z : Domain m n) (F : V n → ℝ) :=
  let B := {v | speed g z v < 1}
  (∫ v in B, F ((speed g z v)⁻¹ • v)) / volume.real B

abbrev Flow (m n : ℕ) := Domain m n → V n → ℝ → V n × V n

def spray (P : Flow m n) (z : Domain m n) (v : V n) (r : ℝ) :=
  let y := P z v r
  (z.1,y.1) ∈ U ∧ HasDerivAt (P z v)
    (y.2, fun k => -(∑ i, ∑ j, gamma g (z.1,y.1) k i j * y.2 i * y.2 j)) r

def avg (P : Flow m n) (r : ℝ) (u : Domain m n → ℝ) (z : Domain m n) :=
  angular g z fun v => u (z.1,(P z v r).1)

end IndexGeometry.GEO12.SupportDistribution

namespace Specs.IndexGeometry.GEO12.SupportDistribution
open _root_.IndexGeometry.GEO12.SupportDistribution

/-- m = 0 gives the static chart and m = 1 gives the spacetime chart. -/
def distribution : Prop :=
  ∀ {m n} (U : Set (Domain m n)) (g : MetricField m n), Regular U g →
  ∀ u b, LocallyLipschitzOn U u → AEStronglyMeasurable b (volume.restrict U) →
  (∀ z ∈ U, ∃ C : ℝ, ∀ᶠ w in 𝓝 z, |b w| ≤ C) → supports U g u b →
  ∀ φ, test U φ → (∀ z ∈ U, 0 ≤ φ z) →
    (∫ z in U, -pairing g u φ z * density g z) ≤
      ∫ z in U, b z * φ z * density g z

def sphere : Prop :=
  ∀ {m n} (U : Set (Domain m n)) (g : MetricField m n), Regular U g → 0 < n →
  ∀ K : Set (Domain m n), IsCompact K → K ⊆ U →
  ∃ (P : Flow m n) (a : ℝ), 0 < a ∧
    (∀ z ∈ K, ∀ v, speed g z v = 1 → P z v 0 = (z.2,v) ∧
      ∀ r, |r| < a → spray U g P z v r) ∧
    ∀ r, |r| < a → ∀ u φ : Domain m n → ℝ, ContinuousOn u U → ContinuousOn φ U →
      tsupport u ⊆ K → tsupport φ ⊆ K →
      (∫ z in U, φ z * avg g P r u z * density g z) =
       ∫ z in U, u z * avg g P r φ z * density g z

def chain : Prop :=
  ∀ {m n} (U : Set (Domain m n)), IsOpen U →
  ∀ u : Domain m n → ℝ, LocallyLipschitzOn U u →
  ∀ φ, test U φ → ∀ F : ℝ → ℝ, ContDiff ℝ 1 F →
  let h := fun z => F (u z) * φ z
  test U h ∧
  (∀ᵐ z ∂volume.restrict U, DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ φ z ∧
    HasFDerivAt h ((deriv F (u z) * φ z) • fderiv ℝ u z +
      F (u z) • fderiv ℝ φ z) z) ∧
  ∀ v : Domain m n, (∫ z in U, fderiv ℝ h z v) = 0

def reverseFatou : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (f : ℕ → X → ℝ) (b B : X → ℝ)
    (L : ℝ), (∀ k, Integrable (f k) μ) → Integrable b μ → Integrable B μ →
    (∀ k, f k ≤ᵐ[μ] B) → (∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, f k x ≤ b x + ε) →
    Tendsto (fun k => ∫ x, f k x ∂μ) atTop (𝓝 L) → L ≤ ∫ x, b x ∂μ
end Specs.IndexGeometry.GEO12.SupportDistribution
