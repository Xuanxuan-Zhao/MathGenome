import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits

noncomputable section

open Set

namespace Specs.YeChenExp.MRegular

abbrev rescaledCoefficient_type := (ℂ → ℂ) → (ℕ → ℝ) → ℕ → ℂ → ℂ

/-- Pullback under a positive real dilation, whose derivative phase is one. -/
def rescaledCoefficient : rescaledCoefficient_type :=
  fun μ r n z => μ ((r n : ℂ) * z)

abbrev IsRegularFieldChart_type :=
  Limits.FreeUltrafilter → (ℕ → ℝ) → (ℂ → ℂ) → Set ℂ → (ℂ → ℂ) → ℂ → Prop

/-- In the univalent coordinate `φ`, the local limit is the constant
unit coefficient `ω`. The rescaled coefficients are defined on the plane. -/
def IsRegularFieldChart : IsRegularFieldChart_type :=
  fun U r μ V φ ω =>
    Base.UnivalentOn V φ ∧ ‖ω‖ = 1 ∧
      Field.LocallyL1ConvergesOn (Limits.freeFilter U) (fun _ => univ) V
        (rescaledCoefficient μ r) (Field.pullback φ (fun _ => ω))

abbrev regularLocus_type :=
  Limits.FreeUltrafilter → (ℕ → ℝ) → (ℂ → ℂ) → Set ℂ

/-- The open chart neighborhoods witnessing convergence to a univalent line field
determine the regular locus at the chosen scales and ultrafilter. -/
def regularLocus : regularLocus_type :=
  fun U r μ => {z | ∃ V : Set ℂ, z ∈ V ∧ ∃ φ ω, IsRegularFieldChart U r μ V φ ω}

abbrev regularField_type :=
  Limits.FreeUltrafilter → (ℕ → ℝ) → (ℂ → ℂ) → ℂ → ℂ

/-- Evaluate a local limiting representative at each regular point, extending
the coefficient by zero off the regular locus. -/
def regularField : regularField_type :=
  fun U r μ z => by
    classical
    exact if h : z ∈ regularLocus U r μ then
      let hφω := (Classical.choose_spec h).2
      let φ := Classical.choose hφω
      let ω := Classical.choose (Classical.choose_spec hφω)
      Field.pullback φ (fun _ => ω) z
    else 0

end Specs.YeChenExp.MRegular
