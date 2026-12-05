import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.HilbertOperator

/-! The interval indicator in the example on the two strong Hilbert endpoints. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Specs.AN06.SingularIntegrals.HilbertEndpoints

open Specs.AN06.SingularIntegrals.HilbertOperator (LineL2 hilbert hilbertKernel)

noncomputable section

abbrev intervalInputType : Type := LineL2 ℂ

/-- The native Lebesgue L² class of the indicator of the open interval. -/
def intervalInput : intervalInputType :=
  indicatorConstLp 2 (s := Ioo (0 : ℝ) 1) measurableSet_Ioo (by simp [Real.volume_Ioo]) 1

abbrev intervalImageType : Type := ℝ → ℂ

/-- The logarithmic representative. Its values at the two endpoints are immaterial. -/
def intervalImage : intervalImageType :=
  fun x => ((Real.pi⁻¹ * Real.log |x / (x - 1)| : ℝ) : ℂ)

def intervalInputSpec : Prop :=
  let f := (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℂ))
  (intervalInput : ℝ → ℂ) =ᵐ[volume] f ∧ MemLp f 1 volume ∧ MemLp f ∞ volume

def intervalFormulaType : Prop :=
  (hilbert intervalInput : ℝ → ℂ) =ᵐ[volume] intervalImage

/-- Away from the closed support there is an ordinary absolutely convergent
convolution integral, with the stated value at each point. -/
def intervalOffSupportType : Prop :=
  ∀ x : ℝ, x ∉ Icc (0 : ℝ) 1 →
    IntegrableOn (fun y : ℝ => hilbertKernel (x - y)) (Ioo (0 : ℝ) 1) volume ∧
    (∫ y in Ioo (0 : ℝ) 1, hilbertKernel (x - y) ∂volume) = intervalImage x

def intervalPrincipalValueType : Prop :=
  ∀ x : ℝ, x ≠ 0 → x ≠ 1 →
    Tendsto (fun ε : ℝ => ∫ t in {t : ℝ | ε < |t|},
      hilbertKernel t * (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) (x - t) ∂volume)
      (𝓝[>] 0) (𝓝 (intervalImage x))

def endpointFailureType : Prop :=
  ¬ MemLp (hilbert intervalInput : ℝ → ℂ) 1 volume ∧
  ¬ MemLp (hilbert intervalInput : ℝ → ℂ) ∞ volume

end
end Specs.AN06.SingularIntegrals.HilbertEndpoints
