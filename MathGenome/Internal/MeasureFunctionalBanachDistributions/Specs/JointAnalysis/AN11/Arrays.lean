import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_01
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.PeetreMaximal

noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales

namespace Specs.JointAnalysis.AN11.Arrays

abbrev ComponentsValue (d : ℕ) (p : ℝ≥0∞) :=
  ℕ → Lp ℂ p (volume : Measure (Euclidean d))

variable {d : ℕ}

def bNormValue (s : ℝ) (p q : ℝ≥0∞) (g : ComponentsValue d p) : ℝ≥0∞ :=
  besovExpression (fun j : ℕ => (j : ℤ)) s p q (fun j => ⇑(g j))

def fNormValue (s : ℝ) (p q : ℝ≥0∞) (g : ComponentsValue d p) : ℝ≥0∞ :=
  triebelLizorkinExpression (fun j : ℕ => (j : ℤ)) s p q (fun j => ⇑(g j))

def bSpaceValue (d : ℕ) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Set (ComponentsValue d p) := {g | bNormValue s p q g < ∞}

def fSpaceValue (d : ℕ) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p < ∞)] [Fact (1 ≤ q)] :
    Set (ComponentsValue d p) := {g | fNormValue s p q g < ∞}

def CoversValue (r : InhomogeneousResolution d) (C : ℝ) : Prop :=
  0 < C ∧ ∀ j, tsupport (r.symbol j).toFun ⊆ Metric.closedBall 0 (C * (2 : ℝ)^j)

def endpointSpaceValue (d : ℕ) (C s : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Set (ComponentsValue d 1) :=
  letI : Fact ((1 : ℝ≥0∞) < ∞) := ⟨ENNReal.one_lt_top⟩
  {g | g ∈ fSpaceValue d s 1 q ∧
    ∀ j, PeetreMaximal.frequencySupportIn (g j) (C * (2 : ℝ)^j)}

abbrev FiltersValue (d : ℕ) := CompactSymbol d × AnnularSymbol d

def symbolValue (ψ : FiltersValue d) : ℕ → CompactSymbol d
  | 0 => ψ.1
  | k+1 => ψ.2.toCompactSymbol.dyadicDilate ((k : ℤ) + 1)

/-- R, a and b prescribe the enlarged low radius and annular bounds. -/
def AdmissibleValue (r : InhomogeneousResolution d) (R a b : ℝ) (ψ : FiltersValue d) : Prop :=
  0 < R ∧ tsupport r.low.toFun ⊆ Metric.ball 0 R ∧
  0 < a ∧ a < r.annular.innerRadius ∧ r.annular.outerRadius < b ∧
  tsupport ψ.1.toFun ⊆ Metric.closedBall 0 R ∧
  tsupport ψ.2.toFun ⊆ {ξ | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b} ∧
  ∀ j ξ, ξ ∈ tsupport (r.symbol j).toFun → symbolValue ψ j ξ = 1

def filtersExistType : Prop :=
  ∀ {d : ℕ} (r : InhomogeneousResolution d) (R a b : ℝ),
    0 < R → tsupport r.low.toFun ⊆ Metric.ball 0 R →
    0 < a → a < r.annular.innerRadius → r.annular.outerRadius < b →
    ∃ ψ, AdmissibleValue r R a b ψ

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def synthesisTermValue (ψ : FiltersValue d) (g : ComponentsValue d p) (j : ℕ) :
    Tempered.Distribution d :=
  block (symbolValue ψ j) (Tempered.regularLp (g j))

def HasSynthesisValue (ψ : FiltersValue d) (g : ComponentsValue d p)
    (T : Tempered.Distribution d) : Prop := HasSum (synthesisTermValue ψ g) T

/-- Used on the summability domain, with convergence in the weak dual. -/
def synthesisValue (ψ : FiltersValue d) (g : ComponentsValue d p) : Tempered.Distribution d :=
  ∑' j, synthesisTermValue ψ g j

-- Types
abbrev ComponentsType := type_of% (@ComponentsValue)
abbrev bNormType := type_of% (@bNormValue)
abbrev fNormType := type_of% (@fNormValue)
abbrev bSpaceType := type_of% (@bSpaceValue)
abbrev fSpaceType := type_of% (@fSpaceValue)
abbrev CoversType := type_of% (@CoversValue)
abbrev endpointSpaceType := type_of% (@endpointSpaceValue)
abbrev FiltersType := type_of% (@FiltersValue)
abbrev symbolType := type_of% (@symbolValue)
abbrev AdmissibleType := type_of% (@AdmissibleValue)
abbrev synthesisTermType := type_of% (@synthesisTermValue)
abbrev HasSynthesisType := type_of% (@HasSynthesisValue)
abbrev synthesisType := type_of% (@synthesisValue)

end Specs.JointAnalysis.AN11.Arrays
