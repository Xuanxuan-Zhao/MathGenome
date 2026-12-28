import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PeriodicEnergy

noncomputable section
open MeasureTheory Filter
open scoped unitInterval Topology
namespace FourVolumeAnalysis.AN17.PeriodicUpper
open PrimitiveSpace PeriodicEnergy

def flux (a : ℝ → ℝ) (v : X) (ε : ℝ) (x : I) : ℝ :=
  PeriodicEnergy.Spec.harmonic a * ((a (x.val / ε))⁻¹ * v.val x)

def correction (a : ℝ → ℝ) (v : X) (ε : ℝ) : ℝ := ∫ x, flux a v ε x

def Spec.recovery : Prop :=
  ∀ (a : ℝ → ℝ) (α β : ℝ), assumptions a α β →
  ∀ (v : X) (ε : ℕ → ℝ), (∀ j, 0 < ε j) → Tendsto ε atTop (𝓝 0) →
    Tendsto (fun j => correction a v (ε j)) atTop (𝓝 0) ∧
    ∃ w : ℕ → X,
      (∀ j, ⇑(w j).val =ᵐ[volume] fun x => flux a v (ε j) x - correction a v (ε j)) ∧
      (∀ j, primitive (w j) 0 = 0 ∧ primitive (w j) 1 = 0) ∧
      TendstoUniformly (fun j => primitive (w j)) (primitive v) atTop ∧
      Tendsto (fun j => quadratic a (ε j) (w j)) atTop
        (𝓝 (PeriodicEnergy.Spec.harmonic a * ∫ x : I, (v.val x)^2))

end FourVolumeAnalysis.AN17.PeriodicUpper
