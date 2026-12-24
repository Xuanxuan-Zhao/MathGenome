import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

noncomputable section

open Filter Function
open scoped Topology Asymptotics

namespace Specs.YeChenExp.MThreeData

abbrev ThreeMarkedOrbitData_type := Type

/-- Data at a single scale. Indices 0, 1, and 2 correspond to the paper's
marks 1, 2, and 3. The three durations are independent. -/
structure ThreeMarkedOrbitData where
  a : ℝ
  b : ℝ
  z : Fin 3 → ℂ
  duration : Fin 3 → ℕ

abbrev ThreeMarkedOrbitData_value : ThreeMarkedOrbitData_type := ThreeMarkedOrbitData

abbrev Q_type := ThreeMarkedOrbitData → ℝ

def Q : Q_type := fun s => Real.sqrt (s.a * s.b)

abbrev d_type := ThreeMarkedOrbitData → ℝ

def d : d_type := fun s => Real.sqrt (s.a * Q s)

abbrev Admissible_type := Exp.Parameter → Filter ℕ → (ℕ → ThreeMarkedOrbitData) → Prop

/-- The scale and orbit hypotheses of (8.6) for a fixed exponential map.
Use the filter of the paper's free ultrafilter for its default limit. -/
def Admissible : Admissible_type := fun c l s =>
  Tendsto (fun k => (s k).b) l (𝓝 0) ∧
  (∀ᶠ k in l, 0 < (s k).a ∧ 0 < (s k).b) ∧
  (fun k => (s k).a) =o[l] (fun k => (s k).b) ∧
  Limits.Asymp l (fun k => ‖(s k).z 0‖) (fun k => d (s k)) ∧
  Limits.Asymp l (fun k => ‖(s k).z 1‖) (fun k => d (s k)) ∧
  Limits.Asymp l (fun k => ‖(s k).z 0 - (s k).z 1‖) (fun k => d (s k)) ∧
  Limits.Asymp l (fun k => ‖(s k).z 2‖) (fun k => Q (s k)) ∧
  ∀ᶠ k in l, ∀ i : Fin 3,
    2 ≤ (s k).duration i ∧
    (∀ j : ℕ, 1 ≤ j → j < (s k).duration i →
      (s k).b ≤ ‖(Exp.f (c : ℂ))^[j] ((s k).z i)‖) ∧
    ‖(Exp.f (c : ℂ))^[(s k).duration i] ((s k).z i)‖ ≤ (s k).a

abbrev punctures_type := Exp.Parameter → ThreeMarkedOrbitData → Set ℂ

/-- The set denoted by `𝒬` in the appendix. Only intermediate positive times are used in the orbit union. -/
def punctures : punctures_type := fun c s =>
  {0, s.z 2} ∪ {w | ∃ (i : Fin 3) (j : ℕ),
    1 ≤ j ∧ j < s.duration i ∧ (Exp.f (c : ℂ))^[j] (s.z i) = w}

abbrev X_type := Exp.Parameter → ThreeMarkedOrbitData → Set ℂ

def X : X_type := fun c s => (punctures c s)ᶜ

abbrev Y_type := Exp.Parameter → ThreeMarkedOrbitData → Set ℂ

def Y : Y_type := fun c s => Exp.f (c : ℂ) ⁻¹' X c s

abbrev h_type := Exp.Parameter → ThreeMarkedOrbitData → ℝ

def h : h_type := fun c s => Real.log (‖s.z 2‖ / ‖(c : ℂ)‖)

abbrev J_type := ThreeMarkedOrbitData → ℝ

def J : J_type := fun s => min (Real.log (‖s.z 2‖ / d s)) (Real.log (s.b / ‖s.z 2‖))

end Specs.YeChenExp.MThreeData
