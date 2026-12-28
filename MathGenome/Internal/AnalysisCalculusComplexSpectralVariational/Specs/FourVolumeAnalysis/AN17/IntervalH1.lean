import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.IntervalPrimitive

noncomputable section
open MeasureTheory Set TopologicalSpace VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.IntervalH1

def coord : Domain 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

def unitOpen : Opens (Domain 1) :=
  ⟨coord ⁻¹' Ioo 0 1, isOpen_Ioo.preimage coord.continuous⟩

abbrev Space := H1 unitOpen 1
abbrev μ : Measure ℝ := volume.restrict (Ioo 0 1)

def valFn (u : Space) (t : ℝ) : ℝ := value unitOpen 1 Exponent.two u (coord.symm t) 0
def gradFn (u : Space) (t : ℝ) : ℝ := gradient unitOpen 1 Exponent.two u (coord.symm t) (0,0)

def Represents (u : Space) (f : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval f 0 1 ∧ MemLp (deriv f) 2 μ ∧
  valFn u =ᵐ[μ] f ∧ gradFn u =ᵐ[μ] deriv f

def identificationSpec : Prop :=
  (∀ u : Space, ∃ f, Represents u f) ∧
  (∀ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 1 → MemLp (deriv f) 2 μ →
    ∃! u : Space, Represents u f) ∧
  (∀ (u : Space) (f g : ℝ → ℝ), Represents u f → Represents u g → EqOn f g (Icc 0 1)) ∧
  (∀ (u : Space) (f : ℝ → ℝ), Represents u f →
    ‖u‖ ^ 2 = (∫ t, (f t)^2 ∂μ) + ∫ t, (deriv f t)^2 ∂μ) ∧
  (∀ (u : Space) (f : ℝ → ℝ), Represents u f → ∀ x ∈ Icc (0 : ℝ) 1,
    |f x| ≤ (∫ t, |f t| ∂μ) + ∫ t, |deriv f t| ∂μ)

end FourVolumeAnalysis.AN17.IntervalH1
