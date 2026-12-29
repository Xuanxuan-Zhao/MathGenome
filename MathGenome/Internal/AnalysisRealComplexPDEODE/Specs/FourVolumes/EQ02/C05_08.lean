import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.LaSalle
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_03
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set Filter Topology D13Unified Real
noncomputable section
namespace FourVolumes.EQ02.C05_08
universe u
def principleSpec : Prop := LaSalle.principleSpec.{u}

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def field (b : ℝ) (z : Plane) : Plane := !₂[z 1, -sin (z 0) - b * z 1]
def energy (z : Plane) := z 1 ^ 2 / 2 + 1 - cos (z 0)
def well (c : ℝ) : Set Plane := {z | |z 0| < π ∧ energy z ≤ c}

def ode (b : ℝ) : AutonomousODE Plane where
  domain := univ
  isOpen_domain := isOpen_univ
  field := fun z => field b z.val
  continuous_field := by
    apply Continuous.comp (g := field b) _ continuous_subtype_val
    apply (contDiff_piLp 2 (𝕜 := ℝ) (n := 1)).mpr _ |>.continuous
    intro i
    fin_cases i <;> simp [field] <;> fun_prop

def pendulumSpec : Prop :=
  ∀ b : ℝ, 0 < b →
    UniformlyStable (Ici 0 ×ˢ univ) (fun _ => field b) ∧
    (∀ z, LyapunovDerivative energy (field b) z = -b * z 1 ^ 2) ∧
    ∀ c : ℝ, 0 < c → c < 2 →
      well c ∈ 𝓝 (0 : Plane) ∧ IsCompact (well c) ∧
      PositivelyInvariant univ (field b) (well c) ∧
      LaSalle.core (ode b) (well c) energy = {0} ∧
      ∀ I x, LaSalle.forwardMax (ode b) I x → x 0 ∈ well c →
        Ici 0 ⊆ I ∧ Tendsto x atTop (𝓝 0)
end FourVolumes.EQ02.C05_08
