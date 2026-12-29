import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.Energies

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve

/-- Sq denotes the second case at a finite exceptional value, using u². -/
inductive ChartRow where
  | IInf | IIInf | III₀ | III₀Sq | IV₀ | IV₀Sq | IVInf
  | V₀ | V₀Sq | V₁ | V₁Sq | VI₀ | VI₀Sq
  deriving DecidableEq

namespace ChartRow

def energy : ChartRow → EnergyRow
  | .IInf => .I
  | .IIInf => .II
  | .III₀ | .III₀Sq => .III₀
  | .IV₀ | .IV₀Sq => .IV₀
  | .IVInf => .IVInf
  | .V₀ | .V₀Sq => .V₀
  | .V₁ | .V₁Sq => .V₁
  | .VI₀ | .VI₀Sq => .VI₀

def value : ChartRow → Option ℂ
  | .IInf | .IIInf | .IVInf => none
  | .V₁ | .V₁Sq => some 1
  | _ => some 0

def admissible (r : ChartRow) (p : Parameters) : Prop :=
  match r with
  | .III₀ | .V₁ => p.δ ≠ 0
  | .III₀Sq => p.δ = 0 ∧ p.β ≠ 0
  | .V₁Sq => p.δ = 0 ∧ p.γ ≠ 0
  | .IV₀ | .V₀ | .VI₀ => p.β ≠ 0
  | .IV₀Sq | .V₀Sq | .VI₀Sq => p.β = 0
  | _ => True

/-- Zero is a dummy sign in the three unsigned rows. -/
def sign (r : ChartRow) (p : Parameters) (s : ℂ) : Prop :=
  match r with
  | .IInf | .IIInf | .IVInf => s^2 = 1
  | .III₀ => s^2 = -p.δ
  | .III₀Sq => s^2 = -p.β/2
  | .IV₀ | .V₀ | .VI₀ => s^2 = -2*p.β
  | .V₁ => s^2 = -2*p.δ
  | .V₁Sq => s^2 = -p.γ/2
  | _ => s = 0

def k : ChartRow → ℕ
  | .IInf => 6
  | .IIInf => 4
  | .III₀ | .III₀Sq | .V₁ | .V₁Sq => 2
  | .IVInf => 3
  | .IV₀ | .V₀ | .VI₀ => 1
  | _ => 0

def Y (r : ChartRow) (x u : ℂ) : ℂ :=
  match r with
  | .IInf => 1/u^2
  | .IIInf | .IVInf => 1/u
  | .III₀ => x*u
  | .III₀Sq => x*u^2
  | .IV₀ | .V₀ => u
  | .IV₀Sq | .V₀Sq => u^2
  | .V₁ => 1+x*u
  | .V₁Sq => 1+x*u^2
  | .VI₀ => u/(x-1)
  | .VI₀Sq => u^2/(x-1)

def F (r : ChartRow) (p : Parameters) (s x u : ℂ) : ℂ :=
  match r with
  | .IInf => s*(1+x*u^4/4)+u^5/4
  | .IIInf => s*(1+x*u^2/2+p.α*u^3)+u^3/2
  | .III₀ => (s-p.β*u/s)/x
  | .III₀Sq | .V₀ | .V₁Sq => s/x
  | .IV₀ | .VI₀ => s
  | .IVInf => s+2*s*x*u+(2-2*s*p.α)*u^2
  | .V₁ => s/x+s*(1+p.γ/(2*p.δ*x))*u
  | .IV₀Sq | .V₀Sq | .VI₀Sq => 0

def velocity (r : ChartRow) (p : Parameters) (s x u v : ℂ) : ℂ :=
  r.F p s x u + u^r.k * v

def Z (r : ChartRow) (x u d : ℂ) : ℂ :=
  deriv (fun t => r.Y t u) x + deriv (r.Y x) u * d

/-- Domain for the uncancelled rational expressions. -/
def regular (r : ChartRow) (x u : ℂ) : Prop :=
  u ≠ 0 ∧ r.energy.regular x (r.Y x u) ∧ deriv (r.Y x) u ≠ 0

def R (r : ChartRow) (p : Parameters) (x u d : ℂ) : ℂ :=
  (rhs r.energy.equation p x (r.Y x u) (r.Z x u d) -
    deriv (deriv (fun t => r.Y t u)) x -
    2 * deriv (fun w => deriv (fun t => r.Y t w) x) u * d -
    deriv (deriv (r.Y x)) u * d^2) / deriv (r.Y x) u

def scaledEnergy (r : ChartRow) (p : Parameters) (x u d : ℂ) : ℂ :=
  u^r.k * r.energy.E p x (r.Y x u) (r.Z x u d)

def reductionAt (r : ChartRow) (p : Parameters) (s a : ℂ) : Prop :=
  ∃ A₂ A₁ A₀ H : ℂ × ℂ → ℂ,
    AnalyticAt ℂ A₂ (a,0) ∧ AnalyticAt ℂ A₁ (a,0) ∧
    AnalyticAt ℂ A₀ (a,0) ∧ AnalyticAt ℂ H (a,0) ∧
    (∀ᶠ x in 𝓝 a, A₂ (x,0) = (r.k : ℂ)/2 ∧ A₁ (x,0) = 0) ∧
    ∀ᶠ w : ℂ × ℂ in 𝓝 (a,0),
      let x := w.1
      let u := w.2
      let f := r.F p s
      u ≠ 0 → r.regular x u ∧
        (∀ d : ℂ, u*r.R p x u d = A₂ w*d^2 + A₁ w*d + A₀ w) ∧
        u*r.R p x u (f x u) - u*(deriv (fun t => f t u) x +
          deriv (f x) u * f x u) = u^(r.k+1)*H w

def energyAt (r : ChartRow) (p : Parameters) (a : ℂ) : Prop :=
  ∃ M N C : ℂ × ℂ → ℂ,
    AnalyticAt ℂ M (a,0) ∧ AnalyticAt ℂ N (a,0) ∧
    AnalyticAt ℂ C (a,0) ∧ M (a,0) ≠ 0 ∧
    (∀ᶠ w : ℂ × ℂ in 𝓝 (a,0), w.2 ≠ 0 → ∀ d : ℂ,
      r.scaledEnergy p w.1 w.2 d = M w*d^2 + N w*d + C w) ∧
    (0 < r.k →
      (∃ s : ℂ, r.sign p s ∧ r.sign p (-s) ∧ r.F p s a 0 ≠ r.F p (-s) a 0) ∧
      ∀ s : ℂ, r.sign p s → ∃ H : ℂ × ℂ → ℂ, AnalyticAt ℂ H (a,0) ∧
        ∀ᶠ w : ℂ × ℂ in 𝓝 (a,0), w.2 ≠ 0 →
          r.scaledEnergy p w.1 w.2 (r.F p s w.1 w.2) = w.2^r.k * H w)

/-- The second coordinate is y minus the finite value, or 1/y at infinity. -/
def liftingAt (r : ChartRow) (a : ℂ) : Prop :=
  ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ w : ℂ × ℂ in 𝓝 (a,0),
    let x := w.1
    let y := match r.value with
      | none => w.2⁻¹
      | some b => b + w.2
    w.2 ≠ 0 → ordinary r.energy.equation x y →
      ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g (x,y) ∧ g (x,y) ∈ U ∧
        ∀ᶠ z : ℂ × ℂ in 𝓝 (x,y), r.regular z.1 (g z) ∧ r.Y z.1 (g z) = z.2

def conditions (r : ChartRow) : Prop :=
  ∀ p : Parameters, r.admissible p → ∀ a ∈ base r.energy.equation,
    (∀ s : ℂ, r.sign p s → r.reductionAt p s a) ∧ r.energyAt p a ∧ r.liftingAt a

namespace Spec
def energyType := ChartRow → EnergyRow
def valueType := ChartRow → Option ℂ
def admissibleType := ChartRow → Parameters → Prop
def signType := ChartRow → Parameters → ℂ → Prop
def kType := ChartRow → ℕ
def YType := ChartRow → ℂ → ℂ → ℂ
def FType := ChartRow → Parameters → ℂ → ℂ → ℂ → ℂ
def velocityType := ChartRow → Parameters → ℂ → ℂ → ℂ → ℂ → ℂ
def ZType := ChartRow → ℂ → ℂ → ℂ → ℂ
def regularType := ChartRow → ℂ → ℂ → Prop
def RType := ChartRow → Parameters → ℂ → ℂ → ℂ → ℂ
def scaledEnergyType := ChartRow → Parameters → ℂ → ℂ → ℂ → ℂ
def reductionAtType := ChartRow → Parameters → ℂ → ℂ → Prop
def energyAtType := ChartRow → Parameters → ℂ → Prop
def liftingAtType := ChartRow → ℂ → Prop
def conditionsType := ChartRow → Prop
end Spec
end ChartRow
end JointExpansions.AN14.Painleve
