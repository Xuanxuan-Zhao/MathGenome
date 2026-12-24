import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MThreeData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Limits

noncomputable section

open Filter Function
open scoped Topology Asymptotics

namespace YeChenExp

/-- Two radii, three starting marks, and three individual durations at one scale. -/
abbrev ThreeMarkedOrbitData := Specs.YeChenExp.MThreeData.ThreeMarkedOrbitData

namespace ThreeMarkedOrbitData

/-- The geometric mean of the terminal and intermediate radii. -/
def Q (s : ThreeMarkedOrbitData) : ℝ := Real.sqrt (s.a * s.b)

/-- The geometric mean of the terminal radius and `Q`. -/
def d (s : ThreeMarkedOrbitData) : ℝ := Real.sqrt (s.a * Q s)

/-- Conditions (8.6) along the chosen filter. The parameter is fixed and
each orbit has its own duration at each index. -/
def Admissible (c : Parameter) (l : Filter ℕ) (s : ℕ → ThreeMarkedOrbitData) : Prop :=
  Tendsto (fun k => (s k).b) l (𝓝 0) ∧
  (∀ᶠ k in l, 0 < (s k).a ∧ 0 < (s k).b) ∧
  (fun k => (s k).a) =o[l] (fun k => (s k).b) ∧
  Asymp l (fun k => ‖(s k).z 0‖) (fun k => d (s k)) ∧
  Asymp l (fun k => ‖(s k).z 1‖) (fun k => d (s k)) ∧
  Asymp l (fun k => ‖(s k).z 0 - (s k).z 1‖) (fun k => d (s k)) ∧
  Asymp l (fun k => ‖(s k).z 2‖) (fun k => Q (s k)) ∧
  ∀ᶠ k in l, ∀ i : Fin 3,
    2 ≤ (s k).duration i ∧
    (∀ j : ℕ, 1 ≤ j → j < (s k).duration i →
      (s k).b ≤ ‖(f (c : ℂ))^[j] ((s k).z i)‖) ∧
    ‖(f (c : ℂ))^[(s k).duration i] ((s k).z i)‖ ≤ (s k).a

/-- Zero, the third starting mark, and the marks at intermediate positive times. -/
def punctures (c : Parameter) (s : ThreeMarkedOrbitData) : Set ℂ :=
  {0, s.z 2} ∪ {w | ∃ (i : Fin 3) (j : ℕ),
    1 ≤ j ∧ j < s.duration i ∧ (f (c : ℂ))^[j] (s.z i) = w}

def X (c : Parameter) (s : ThreeMarkedOrbitData) : Set ℂ := (punctures c s)ᶜ

def Y (c : Parameter) (s : ThreeMarkedOrbitData) : Set ℂ := f (c : ℂ) ⁻¹' X c s

/-- The real coordinate of the exponential preimages of the third mark. -/
def h (c : Parameter) (s : ThreeMarkedOrbitData) : ℝ :=
  Real.log (‖s.z 2‖ / ‖(c : ℂ)‖)

/-- The smaller of the two logarithmic gaps adjacent to the third mark's modulus. -/
def J (s : ThreeMarkedOrbitData) : ℝ :=
  min (Real.log (‖s.z 2‖ / d s)) (Real.log (s.b / ‖s.z 2‖))

end ThreeMarkedOrbitData
end YeChenExp
