import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Set MeasureTheory ContinuousAlternatingMap
open scoped ContDiff
namespace JointExpansions.AN19.Relative

abbrev Space (m : ℕ) := Fin m → ℂ
abbrev Alt (m k : ℕ) := Space m [⋀^Fin k]→L[ℂ] ℂ
abbrev Form (p m k : ℕ) := Space p × Space m → Alt m k

variable {p m k : ℕ}

def d (a : Form p m k) : Form p m (k+1) :=
  fun x => extDeriv (fun w => a (x.1,w)) x.2

/-- The lowering operator. In degree zero the lowering term is omitted. -/
def H (a : Form p m (k+1)) : Form p m k :=
  fun x => ∫ t in (0 : ℝ)..1, (t : ℂ)^k • (a (x.1,(t : ℂ) • x.2)).curryLeft x.2

def Radial (U : Set (Space p × Space m)) : Prop :=
  ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x.1,(t : ℂ) • x.2) ∈ U

/-- Smooth over the complex field in all variables jointly. -/
def Holo (U : Set (Space p × Space m)) (a : Form p m k) := ContDiffOn ℂ ∞ a U

def relativePoincareType : Prop :=
  ∀ {p m : ℕ} {U : Set (Space p × Space m)}, IsOpen U → Radial U →
    (∀ {k : ℕ} (a : Form p m k), Holo U a →
      Holo U (d a) ∧ EqOn (d (d a)) 0 U) ∧
    (∀ {k : ℕ} (a : Form p m (k+1)), Holo U a →
      Holo U (H a) ∧ EqOn (d (H a) + H (d a)) a U ∧
      (EqOn (d a) 0 U → EqOn (d (H a)) a U)) ∧
    (∀ a : Form p m 0, Holo U a →
      EqOn (H (d a)) (fun x => a x - a (x.1,0)) U ∧
      (EqOn (d a) 0 U ↔ ∀ x ∈ U, a x = a (x.1,0)))

end JointExpansions.AN19.Relative
