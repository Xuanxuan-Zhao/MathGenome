import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D03_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Defects

noncomputable section
open D12Complex D12Complex.LocalQuotientsArithmetic Filter
namespace FourVolumeAnalysis.Nevanlinna

/-- A nonconstant meromorphic plane map which is not a filled rational function. -/
def TranscendentalMeromorphic (F : Map) : Prop :=
  NonconstantMap F ∧ ¬ ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
    F = fill (fun z => P.eval z / Q.eval z)

/-- Nevanlinna's defect δ at a sphere value. -/
def defect (F : Map) (a : RiemannSphere) : EReal :=
  1 - limsup (fun r : ℝ => ((counting F a r / characteristic F r : ℝ) : EReal)) atTop

/-- The defect Θ obtained by counting each preimage only once. -/
def reducedDefect (F : Map) (a : RiemannSphere) : EReal :=
  1 - limsup (fun r : ℝ => ((reducedCounting F a r / characteristic F r : ℝ) : EReal)) atTop

def totalDefect (F : Map) : EReal :=
  ⨆ s : Finset RiemannSphere, ∑ a ∈ s, defect F a

def totalReducedDefect (F : Map) : EReal :=
  ⨆ s : Finset RiemannSphere, ∑ a ∈ s, reducedDefect F a

end FourVolumeAnalysis.Nevanlinna
