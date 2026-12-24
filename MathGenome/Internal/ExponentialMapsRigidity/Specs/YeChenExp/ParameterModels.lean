import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp

noncomputable section

open Function Set

namespace Specs.YeChenExp.ParameterModels

open Exp

abbrev additiveExp_type := ℂ → ℂ → ℂ

def additiveExp : additiveExp_type := fun c z => Complex.exp z + c

abbrev scaledExp_type := ℂ → ℂ → ℂ

def scaledExp : scaledExp_type := fun param z => Complex.exp (param * z)

abbrev expParameter_type := ℂ → Parameter

def expParameter : expParameter_type := fun c => ⟨Complex.exp c, Complex.exp_ne_zero c⟩

abbrev additiveHyperbolic_type := ℂ → Prop

def additiveHyperbolic : additiveHyperbolic_type := fun c =>
  ∃ (p : ℕ) (z : ℂ), (0 < p ∧ (additiveExp c)^[p] z = z) ∧
    ‖deriv ((additiveExp c)^[p]) z‖ < 1

def additiveExp_conjugacy_type : Prop :=
  ∀ (param : Parameter) (c : ℂ), Complex.exp c = (param : ℂ) →
    Bijective (fun z => z + c) ∧ Semiconj (fun z => z + c) (f param) (additiveExp c)

def scaledExp_conjugacy_type : Prop :=
  ∀ param : Parameter,
    Bijective (fun z : ℂ => z / (param : ℂ)) ∧
      Semiconj (fun z : ℂ => z / (param : ℂ)) (f param) (scaledExp param)

def additiveExp_cycles_type : Prop :=
  ∀ (param : Parameter) (c : ℂ), Complex.exp c = (param : ℂ) → ∀ (p : ℕ) (z : ℂ),
    (PeriodicPoint param p z ↔ 0 < p ∧ (additiveExp c)^[p] (z + c) = z + c) ∧
    deriv ((additiveExp c)^[p]) (z + c) = multiplier param p z ∧
    (Attracting param p z ↔
      (0 < p ∧ (additiveExp c)^[p] (z + c) = z + c) ∧
        ‖deriv ((additiveExp c)^[p]) (z + c)‖ < 1)

def scaledExp_cycles_type : Prop :=
  ∀ (param : Parameter) (p : ℕ) (z : ℂ),
    (PeriodicPoint param p z ↔ 0 < p ∧ (scaledExp param)^[p] (z / (param : ℂ)) = z / (param : ℂ)) ∧
    deriv ((scaledExp param)^[p]) (z / (param : ℂ)) = multiplier param p z ∧
    (Attracting param p z ↔
      (0 < p ∧ (scaledExp param)^[p] (z / (param : ℂ)) = z / (param : ℂ)) ∧
        ‖deriv ((scaledExp param)^[p]) (z / (param : ℂ))‖ < 1)

def expParameter_open_surjective_type : Prop :=
  IsOpenMap expParameter ∧ Surjective expParameter

def additiveHyperbolic_iff_type : Prop :=
  ∀ c : ℂ, additiveHyperbolic c ↔ Hyperbolic (expParameter c)

def dense_additiveHyperbolic_iff_type : Prop :=
  Dense {c : ℂ | additiveHyperbolic c} ↔ Dense {param : Parameter | Hyperbolic param}

end Specs.YeChenExp.ParameterModels
