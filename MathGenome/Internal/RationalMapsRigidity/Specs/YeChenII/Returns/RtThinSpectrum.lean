import MathGenome.HarmonicAnalysis01.Topics.AN06.Fourier

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace YeChenII.ThinSpectrumSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Point := Fin 2 → ℝ
abbrev Frequency := AN06.Fourier.Frequency 2
abbrev Torus := AN06.Fourier.Torus 1 2
abbrev haar := AN06.Fourier.haar 1 2

def lengths (D M : ℝ) : Point := ![D, M]

def cell (D M : ℝ) : Set Point :=
  univ.pi fun j => Ico 0 (lengths D M j)

def cellArea (D M : ℝ) : Measure Point :=
  ENNReal.ofReal ((D * M)⁻¹) • volume.restrict (cell D M)

def quotient (D M : ℝ) (x : Point) : Torus :=
  fun j => ((x j / lengths D M j : ℝ) : AddCircle (1 : ℝ))

def mode (D M : ℝ) (k : Frequency) (x : Point) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    (((k 0 : ℝ) * (x 0 / D) + (k 1 : ℝ) * (x 1 / M) : ℝ) : ℂ))

abbrev CellL2 (D M : ℝ) := Lp ℂ 2 (cellArea D M)
abbrev TorusL2 := Lp ℂ 2 haar

def coefficient (D M : ℝ) (f : CellL2 D M) (k : Frequency) : ℂ :=
  ∫ x, f x * mode D M (-k) x ∂cellArea D M

def endpointNull_type : Prop :=
  ∀ D M : ℝ, volume.restrict (cell D M) =
    volume.restrict (univ.pi fun j => Ioc 0 (lengths D M j))

def quotientMeasurePreserving_type : Prop :=
  ∀ D M : ℝ, 0 < D → D ≤ M →
    MeasurePreserving (quotient D M) (cellArea D M) haar

def cellIntegral_type : Prop :=
  ∀ (D M : ℝ), 0 < D → D ≤ M → ∀ f : Torus → ℂ,
    (∫ t, f t ∂haar) = (D * M)⁻¹ • ∫ x in cell D M, f (quotient D M x)

def modeFormula_type : Prop :=
  ∀ (D M : ℝ) (k : Frequency) (x : Point),
    AN06.Fourier.mode 1 2 k (quotient D M x) = mode D M k x

/-- Every cell class is the restriction of a periodic lift from the unit torus. -/
def periodicLift_type : Prop :=
  ∀ (D M : ℝ), 0 < D → D ≤ M → ∀ f : CellL2 D M,
    ∃ g : TorusL2, (fun x => g (quotient D M x)) =ᵐ[cellArea D M] f

def expansion_type : Prop :=
  ∀ (D M : ℝ), 0 < D → D ≤ M →
    ∃ e : Frequency → CellL2 D M,
      (∀ k, (e k : Point → ℂ) =ᵐ[cellArea D M] mode D M k) ∧
      ∀ f : CellL2 D M, HasSum (fun k => coefficient D M f k • e k) f

def parseval_type : Prop :=
  ∀ (D M : ℝ), 0 < D → D ≤ M → ∀ f : CellL2 D M,
    HasSum (fun k => ‖coefficient D M f k‖ ^ 2) (‖f‖ ^ 2)

end YeChenII.ThinSpectrumSpec

namespace YeChenII.ThinSpectrumSpec

abbrev lengths_type := type_of% lengths
abbrev cell_type := type_of% cell
abbrev cellArea_type := type_of% cellArea
abbrev quotient_type := type_of% quotient
abbrev mode_type := type_of% mode
abbrev coefficient_type := type_of% coefficient

end YeChenII.ThinSpectrumSpec
