import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D01_03

noncomputable section
open MeasureTheory JointExpansions.AN19
namespace JointExpansions.AN16

/-- Store the components multiplied by the square root of the spectral weight. -/
abbrev SpectralSpace (_s : ℝ) := lp (fun l => harmonicL2 l) 2

def spectralWeight (s : ℝ) (l : ℕ) : ℝ := (1 + (l : ℝ) * (l + 1)) ^ s

def spectralCoeff (s : ℝ) (l : ℕ) : SpectralSpace s →ₗ[ℂ] harmonicL2 l where
  toFun u := (Real.sqrt (spectralWeight s l) : ℂ)⁻¹ • u l
  map_add' := by intros; exact smul_add _ _ _
  map_smul' := by intro c u; exact smul_comm (Real.sqrt (spectralWeight s l) : ℂ)⁻¹ c (u l)

def sphereAntipode (x : Direction 3) : Direction 3 :=
  ⟨-x.val, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp x.property)⟩

namespace Expected

def spectralCompletion : Prop := ∀ s : ℝ,
  CompleteSpace (SpectralSpace s) ∧
  (∀ u : SpectralSpace s,
    HasSum (fun l => spectralWeight s l * ‖spectralCoeff s l u‖ ^ 2) (‖u‖ ^ 2)) ∧
  (∀ f : ∀ l, harmonicL2 l,
    Summable (fun l => spectralWeight s l * ‖f l‖ ^ 2) ↔
    ∃! u : SpectralSpace s, ∀ l, spectralCoeff s l u = f l) ∧
  Dense {u : SpectralSpace s | Set.Finite {l | spectralCoeff s l u ≠ 0}}

def spectralParity : Prop :=
  (∀ l, ∀ f ∈ sphericalHarmonics l, ∀ x,
    f (sphereAntipode x) = (-1 : ℂ)^l * f x) ∧
  ∀ s : ℝ, ∃ A : SpectralSpace s →ₗᵢ[ℂ] SpectralSpace s,
    (∀ u l, spectralCoeff s l (A u) = (-1 : ℂ)^l • spectralCoeff s l u) ∧
    (∀ u l, ∀ f ∈ sphericalHarmonics l, ⇑(spectralCoeff s l u).val =ᵐ[sphereAreaProb] f →
      ⇑(spectralCoeff s l (A u)).val =ᵐ[sphereAreaProb] f ∘ sphereAntipode) ∧
    IsClosed {u | A u = u} ∧ IsClosed {u | A u = -u} ∧
    (∀ u, A u = u ↔ ∀ l, Odd l → spectralCoeff s l u = 0) ∧
    (∀ u, A u = -u ↔ ∀ l, Even l → spectralCoeff s l u = 0)

end Expected
end JointExpansions.AN16
