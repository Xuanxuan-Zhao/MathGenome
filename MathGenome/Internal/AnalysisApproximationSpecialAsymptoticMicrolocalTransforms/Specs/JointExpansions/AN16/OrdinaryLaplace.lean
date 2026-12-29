import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_01
import Mathlib.Data.EReal.Basic

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace JointExpansions.AN16

def InitialIntegrable (f : ℝ → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R → IntegrableOn f (Set.Icc 0 R)

def laplacePartial (f : ℝ → ℂ) (s : ℂ) (R : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..R, Complex.exp (-s*t) * f t

def HasOrdinaryLaplace (f : ℝ → ℂ) (s L : ℂ) : Prop :=
  InitialIntegrable f ∧ Tendsto (laplacePartial f s) atTop (𝓝 L)

def OrdinaryConvergent (f : ℝ → ℂ) (s : ℂ) : Prop :=
  ∃ L, HasOrdinaryLaplace f s L

/-- Used at ordinary convergence points only. -/
def ordinaryLaplace (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  limUnder atTop (laplacePartial f s)

def ordinaryAbscissa (f : ℝ → ℂ) : EReal :=
  sInf ((fun s : ℂ => (s.re : EReal)) '' {s | OrdinaryConvergent f s})

namespace Expected
def InitialIntegrableType := (ℝ → ℂ) → Prop
def laplacePartialType := (ℝ → ℂ) → ℂ → ℝ → ℂ
def HasOrdinaryLaplaceType := (ℝ → ℂ) → ℂ → ℂ → Prop
def OrdinaryConvergentType := (ℝ → ℂ) → ℂ → Prop
def ordinaryLaplaceType := (ℝ → ℂ) → ℂ → ℂ
def ordinaryAbscissaType := (ℝ → ℂ) → EReal

def ordinaryLaplace_eq : Prop :=
  ∀ (f : ℝ → ℂ) (s L : ℂ), HasOrdinaryLaplace f s L → ordinaryLaplace f s = L

def ordinaryAbscissa_of_empty : Prop :=
  ∀ f : ℝ → ℂ, (∀ s, ¬ OrdinaryConvergent f s) → ordinaryAbscissa f = ⊤
end Expected
end JointExpansions.AN16
