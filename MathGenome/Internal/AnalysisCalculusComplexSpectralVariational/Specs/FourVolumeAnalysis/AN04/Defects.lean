import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_03
import Mathlib.Data.EReal.BigOperators
import Mathlib.Order.LiminfLimsup

noncomputable section
open D12Complex D12Complex.LocalQuotientsArithmetic Filter
namespace FourVolumeAnalysis.Nevanlinna.Expected

def TranscendentalMeromorphic_type := Map → Prop
/-- Exclude every rational restriction, filling poles and removable
singularities of the polynomial quotient in the sphere. -/
def TranscendentalMeromorphic : TranscendentalMeromorphic_type := fun F =>
  NonconstantMap F ∧ ¬ ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
    F = fill (fun z => P.eval z / Q.eval z)

/- AN04-D03-08. The formulas are used for transcendental meromorphic F.
The full real atTop filter ignores initial radii and retains exceptional
radii of the second main theorem. Take the limsups in the extended reals
so that no prior growth or boundedness proof is needed. -/
def defect_type := Map → RiemannSphere → EReal
def defect : defect_type := fun F a =>
  1 - limsup (fun r : ℝ => ((counting F a r / characteristic F r : ℝ) : EReal)) atTop

def reducedDefect_type := Map → RiemannSphere → EReal
def reducedDefect : reducedDefect_type := fun F a =>
  1 - limsup (fun r : ℝ => ((reducedCounting F a r / characteristic F r : ℝ) : EReal)) atTop

def totalDefect_type := Map → EReal
def totalDefect : totalDefect_type := fun F =>
  ⨆ s : Finset RiemannSphere, ∑ a ∈ s, defect F a

def totalReducedDefect_type := Map → EReal
def totalReducedDefect : totalReducedDefect_type := fun F =>
  ⨆ s : Finset RiemannSphere, ∑ a ∈ s, reducedDefect F a

end FourVolumeAnalysis.Nevanlinna.Expected
