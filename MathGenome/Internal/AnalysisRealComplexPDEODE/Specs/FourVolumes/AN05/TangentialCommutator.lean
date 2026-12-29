import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Mollify
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace FourVolumes.AN05.Tangential

abbrev X (d : ℕ) := Fin d → ℝ
abbrev Chart (d : ℕ) := X d × ℝ
abbrev Fiber (m : ℕ) := Fin m → ℂ
abbrev Mat (m n : ℕ) := Fiber m →L[ℝ] Fiber n
abbrev Field (d m : ℕ) := Chart d → Fiber m
abbrev Coeff (d m n : ℕ) := Chart d → Mat m n

variable {d m n : ℕ}

def strip (d : ℕ) (a : ℝ) : Set (Chart d) := Prod.snd ⁻¹' Ioo (-a) 0
def μ (d : ℕ) (a : ℝ) : Measure (Chart d) := volume.restrict (strip d a)

def Kernel (ρ : X d → ℝ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞)) ρ ∧ HasCompactSupport ρ ∧
    (∀ z, 0 ≤ ρ z) ∧ (∫ z, ρ z) = 1

def shift (p : Chart d) (ε : ℝ) (z : X d) : Chart d := (p.1 - ε • z, p.2)

def J (ρ : X d → ℝ) (ε : ℝ) (v : Field d m) : Field d m :=
  fun p => ∫ z, ρ z • v (shift p ε z)

def axis (i : Fin d) : X d := Pi.single i 1

def db (b : Coeff d m n) (i : Fin d) (p : Chart d) : Mat m n :=
  fderiv ℝ b p (axis i, 0)

/-- Kernel after changing variables y = x - ε z. -/
def comm (ρ : X d → ℝ) (b : Coeff d m n) (i : Fin d) (ε : ℝ)
    (v : Field d m) : Field d n :=
  fun p => ∫ z, let q := shift p ε z
                ((ε⁻¹ * fderiv ℝ ρ z (axis i)) • (b p - b q) +
                  ρ z • db b i q) (v q)

def lower (ρ : X d → ℝ) (c : Coeff d m n) (ε : ℝ) (v : Field d m) : Field d n :=
  fun p => c p (J ρ ε v p) - J ρ ε (fun q => c q (v q)) p

def Localized (a : ℝ) (K : Set (X d)) (v : Field d m) : Prop :=
  MemLp v 2 (μ d a) ∧ ∀ᵐ p ∂μ d a, p.1 ∉ K → v p = 0

def SmoothNear (a : ℝ) (K : Set (X d)) (b : Coeff d m n) : Prop :=
  ∀ p ∈ K ×ˢ Icc (-a) 0, ContDiffAt ℝ (↑(⊤ : ℕ∞)) b p

/-- Only the values and first interior jet on the half-chart are used.
The jet has a continuous limit at each endpoint. -/
def RegularUpTo (a : ℝ) (K : Set (X d)) (b : Coeff d m n) : Prop :=
  ∃ U : Set (X d), IsOpen U ∧ K ⊆ U ∧
    ContinuousOn b (U ×ˢ Icc (-a) 0) ∧
    ∃ D : Chart d → Chart d →L[ℝ] Mat m n, ContinuousOn D (U ×ˢ Icc (-a) 0) ∧
      ∀ p ∈ U ×ˢ Ioo (-a) 0, HasFDerivAt b (D p) p

def BoundedZero (a : ℝ) (c : Coeff d m n) : Prop :=
  ContinuousOn c (strip d a) ∧ ∃ M : ℝ, ∀ p ∈ strip d a, ‖c p‖ ≤ M

/-- Weak interior graph equation in divergence form with the product correction. -/
def Graph (a : ℝ) (A : Mat m n) (B : Fin d → Coeff d m n) (c : Coeff d m n)
    (v : Field d m) (w : Field d n) : Prop :=
  MemLp v 2 (μ d a) ∧ MemLp w 2 (μ d a) ∧
  ∀ φ : Chart d → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
    tsupport φ ⊆ strip d a →
    (∫ p, φ p • w p ∂μ d a) =
    ∫ p, φ p • c p (v p) - fderiv ℝ φ p (0, 1) • A (v p) -
      ∑ i, (fderiv ℝ φ p (axis i, 0) • B i p (v p) +
        φ p • db (B i) i p (v p)) ∂μ d a

def Vanishes (a : ℝ) (f : ℝ → Field d n) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (f ε) 2 (μ d a)) ∧
  Tendsto (fun ε => eLpNorm (f ε) 2 (μ d a)) (𝓝[>] (0 : ℝ)) (𝓝 0)

def Estimate (a : ℝ) (K : Set (X d)) (T : ℝ → Field d m → Field d n) : Prop :=
  (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v, Localized a K v →
    MemLp (T ε v) 2 (μ d a) ∧ eLpNorm (T ε v) 2 (μ d a) ≤ C * eLpNorm v 2 (μ d a)) ∧
  ∀ v, Localized a K v → Vanishes a (fun ε => T ε v)

def output (ρ : X d → ℝ) (B : Fin d → Coeff d m n) (c : Coeff d m n)
    (v : Field d m) (w : Field d n) (ε : ℝ) : Field d n :=
  J ρ ε w + lower ρ c ε v + ∑ i, comm ρ (B i) i ε v

namespace Expected
def firstOrder : Prop :=
  ∀ {d m n : ℕ} {a : ℝ}, 0 < a → ∀ {K : Set (X d)}, IsCompact K →
  ∀ {ρ : X d → ℝ}, Kernel ρ → ∀ {b : Coeff d m n}, SmoothNear a K b →
  ∀ i, Estimate a K (comm ρ b i)

def zeroOrder : Prop :=
  ∀ {d m n : ℕ} {a : ℝ}, 0 < a → ∀ {K : Set (X d)}, IsCompact K →
  ∀ {ρ : X d → ℝ}, Kernel ρ → ∀ {c : Coeff d m n}, BoundedZero a c →
  Estimate a K (lower ρ c)

def graphLimit : Prop :=
  ∀ {d m n : ℕ} {a : ℝ}, 0 < a → ∀ {K : Set (X d)}, IsCompact K →
  ∀ {ρ : X d → ℝ}, Kernel ρ → ∀ (A : Mat m n) {B : Fin d → Coeff d m n}
    {c : Coeff d m n}, (∀ i, SmoothNear a K (B i)) → BoundedZero a c →
  ∀ {v : Field d m} {w : Field d n}, Localized a K v → Graph a A B c v w →
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), Graph a A B c (J ρ ε v) (output ρ B c v w ε)) ∧
    Vanishes a (fun ε => J ρ ε v - v) ∧
    Vanishes a (fun ε => output ρ B c v w ε - w)

def firstOrderUpTo : Prop :=
  ∀ {d m n : ℕ} {a : ℝ}, 0 < a → ∀ {K : Set (X d)}, IsCompact K →
  ∀ {ρ : X d → ℝ}, Kernel ρ → ∀ {b : Coeff d m n}, RegularUpTo a K b →
  ∀ i, Estimate a K (comm ρ b i)

def graphLimitUpTo : Prop :=
  ∀ {d m n : ℕ} {a : ℝ}, 0 < a → ∀ {K : Set (X d)}, IsCompact K →
  ∀ {ρ : X d → ℝ}, Kernel ρ → ∀ (A : Mat m n) {B : Fin d → Coeff d m n}
    {c : Coeff d m n}, (∀ i, RegularUpTo a K (B i)) → BoundedZero a c →
  ∀ {v : Field d m} {w : Field d n}, Localized a K v → Graph a A B c v w →
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), Graph a A B c (J ρ ε v) (output ρ B c v w ε)) ∧
    Vanishes a (fun ε => J ρ ε v - v) ∧
    Vanishes a (fun ε => output ρ B c v w ε - w)

end Expected
end FourVolumes.AN05.Tangential
