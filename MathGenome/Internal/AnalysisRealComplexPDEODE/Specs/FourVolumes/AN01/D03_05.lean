import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D03_01

open SingleVariableAnalysis Filter
open scoped Topology

namespace Specs.FourVolumes.AN01

def realAbelWithoutCesaro : Prop :=
    let a := fun n : ℕ => (-1 : ℝ)^n * (2 * (n : ℝ) + 1)
    RealAbelHasSumValue a 0 ∧
    Tendsto (fun m => realSeriesCesaroMean a (2*m)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun m => realSeriesCesaroMean a (2*m+1)) atTop (𝓝 (-1/2)) ∧
    ¬ RealSeriesCesaroConverges a

def complexAbelWithoutCesaro : Prop :=
    let a := fun n : ℕ => (-1 : ℂ)^n * (2 * (n : ℂ) + 1)
    ComplexAbelHasSumValue a 0 ∧
    Tendsto (fun m => complexSeriesCesaroMean a (2*m)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun m => complexSeriesCesaroMean a (2*m+1)) atTop (𝓝 (-1/2)) ∧
    ¬ ComplexSeriesCesaroConverges a

end Specs.FourVolumes.AN01
