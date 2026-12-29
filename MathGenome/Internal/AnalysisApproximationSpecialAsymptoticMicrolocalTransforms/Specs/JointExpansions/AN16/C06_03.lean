import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C06_01

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ENNReal
namespace JointExpansions.AN16.C06_03

variable {n : ℕ}
abbrev Mask (n : ℕ) := Lp ℂ ∞ (surfaceMeasure n)
abbrev Punctured (n : ℕ) := ↥({0}ᶜ : Set (E n))
def dx (n : ℕ) : Measure (Punctured n) := (euclideanVolume n).comap Subtype.val
def dir (x : Punctured n) : Direction n := (homeomorphUnitSphereProd (E n) x).1
def W (a : Mask n) (w : Direction n) : ℝ≥0∞ :=
  ‖a w‖ₑ ^ 2 + ‖a (antipodal w)‖ₑ ^ 2

/-- Angular multiplication commutes with the offset Fourier multiplier. -/
def data (a : Mask n) (f : SchwartzTests n) (p : Direction n × ℝ) : ℂ :=
  OffsetFilter.Expected.weighted (((n-1 : ℕ) : ℝ)/2) (fun σ : ℝ =>
    ∫ t : ℝ, Complex.exp (-Complex.I * ((t * σ : ℝ) : ℂ)) * (a p.1 * R f p.1 t)
      ∂offsetVolume) p.2

def density (s : ℝ) (f : SchwartzTests n) (x : E n) : ℝ≥0∞ :=
  offsetDensity n s ‖x‖ * ‖fourier f x‖ₑ ^ 2

def scale (n : ℕ) := ENNReal.ofReal ((2 * Real.pi) ^ (n-1))

/-- The object integral omits the null origin. The cone estimate is
cross-multiplied by the positive finite constant. -/
def Expected.result : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (s : ℝ) (f : SchwartzTests n) (a : Mask n),
    let D := eLpNorm (data a f) 2 (radonSobolevMeasure n s) ^ 2
    MemLp (data a f) 2 (radonSobolevMeasure n s) ∧
    D = scale n * ∫⁻ x, W a (dir x) * density s f x.val ∂dx n ∧
    (∀ (U : Set (Direction n)), MeasurableSet U → ∀ b : ℝ, 0 < b →
      (∀ᵐ w ∂(surfaceMeasure n).restrict U, ENNReal.ofReal b ≤ W a w) →
      scale n * ENNReal.ofReal b *
        (∫⁻ x in dir ⁻¹' U, density s f x.val ∂dx n) ≤ D) ∧
    (∀ (U : Set (Direction n)), IsOpen U →
      (∀ᵐ w ∂(surfaceMeasure n).restrict U, W a w = 0) →
      HasCompactSupport (fourier f) →
      tsupport (fourier f) ⊆ Subtype.val '' (dir ⁻¹' U : Set (Punctured n)) →
      D = 0 ∧ (fun p : Direction n × ℝ => a p.1 * R f p.1 p.2)
        =ᵐ[(surfaceMeasure n).prod offsetVolume] 0)

end JointExpansions.AN16.C06_03
