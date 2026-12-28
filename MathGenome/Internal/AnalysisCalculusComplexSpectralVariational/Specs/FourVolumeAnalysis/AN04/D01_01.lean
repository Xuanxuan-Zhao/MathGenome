import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.HardyDisk

noncomputable section
open MeasureTheory Filter
open scoped Real ENNReal Topology
namespace FourVolumeAnalysis.AN04.HardySpec

abbrev Disk := ExpandedFA.PartIV.HardyDiskSpec.Disk
abbrev Circle := ExpandedFA.PartIV.HardyDiskSpec.Circle
abbrev disk := ExpandedFA.PartIV.HardyDiskSpec.disk
abbrev extend := ExpandedFA.PartIV.HardyDiskSpec.zeroExtend

abbrev ηType := Circle → ℂ
def η : ηType := fun t => fourier 1 t

abbrev dmType := Measure Circle
def dm : dmType := AddCircle.haarAddCircle

abbrev holomorphicType := (Disk → ℂ) → Prop
def holomorphic : holomorphicType := fun f => DifferentiableOn ℂ (extend f) disk

abbrev radialType := (Disk → ℂ) → ℝ → Circle → ℂ
def radial : radialType := fun f r t => extend f (r * η t)

-- For holomorphic f and 0 < r < 1 the integrand is continuous on the circle.
abbrev powerMeanType := ℝ → (Disk → ℂ) → ℝ → ℝ
def powerMean : powerMeanType := fun p f r =>
  ∫ t, ‖radial f r t‖ ^ p ∂dm

abbrev MpType := ℝ → (Disk → ℂ) → ℝ → ℝ
def Mp : MpType := fun p f r => powerMean p f r ^ (1 / p)

-- Real suprema are used on the bounded families specified by the class predicates.
abbrev hpNormType := ℝ → (Disk → ℂ) → ℝ
def hpNorm : hpNormType := fun p f => ⨆ r : Set.Ioo (0 : ℝ) 1, Mp p f r

abbrev HpType := ℝ → Set (Disk → ℂ)
def Hp : HpType := fun p =>
  {f | 0 < p ∧ holomorphic f ∧ ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, Mp p f r ≤ C}

abbrev hInfNormType := (Disk → ℂ) → ℝ
def hInfNorm : hInfNormType := fun f => ⨆ z : Disk, ‖f z‖

abbrev HInfType := Set (Disk → ℂ)
def HInf : HInfType := {f | holomorphic f ∧ ∃ C : ℝ, ∀ z : Disk, ‖f z‖ ≤ C}

abbrev coneType := ℝ → Circle → Set ℂ
def cone : coneType := fun A t =>
  {z | z ∈ disk ∧ ‖z - η t‖ < A * (1 - ‖z‖)}

abbrev NTLimitType := (Disk → ℂ) → Circle → ℂ → Prop
def NTLimit : NTLimitType := fun f t w =>
  ∀ A : ℝ, 1 < A → Tendsto (extend f) (𝓝[cone A t] (η t)) (𝓝 w)

abbrev radiusType := ℕ → ℝ
def radius : radiusType := fun n => 1 - 1 / ((n : ℝ) + 2)

abbrev starType := (Disk → ℂ) → Circle → ℂ
def star : starType := by
  classical
  exact fun f t =>
    if h : ∃ w : ℂ, Tendsto (fun n => radial f (radius n) t) atTop (𝓝 w)
    then h.choose else 0

abbrev boundaryNormType := ℝ≥0∞ → (Circle → ℂ) → ℝ≥0∞
def boundaryNorm : boundaryNormType := fun p g => eLpNorm g p dm

abbrev radialLpConvergenceType := ℝ → (Disk → ℂ) → (Circle → ℂ) → Prop
def radialLpConvergence : radialLpConvergenceType := fun p f g =>
  0 < p ∧ MemLp g (ENNReal.ofReal p) dm ∧
  (∀ᶠ r in 𝓝[<] (1 : ℝ), Integrable (fun t => ‖radial f r t - g t‖ ^ p) dm) ∧
  Tendsto (fun r => ∫ t, ‖radial f r t - g t‖ ^ p ∂dm) (𝓝[<] (1 : ℝ)) (𝓝 0)

end FourVolumeAnalysis.AN04.HardySpec
