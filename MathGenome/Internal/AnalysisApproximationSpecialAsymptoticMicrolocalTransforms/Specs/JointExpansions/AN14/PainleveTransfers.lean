import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_EQUATIONS

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.Transfer

inductive Row where
  | iii | v | swap | recip | moving

def eqn : Row → Equation
  | .iii => .III
  | .v => .V
  | _ => .VI

def params (r : Row) (p : Parameters) : Parameters :=
  match r with
  | .iii => ⟨-p.β,-p.α,-p.δ,-p.γ⟩
  | .v => ⟨-p.β,-p.α,-p.γ,p.δ⟩
  | .swap => ⟨p.α,-p.γ,-p.β,p.δ⟩
  | .recip => ⟨-p.β,-p.α,p.γ,p.δ⟩
  | .moving => ⟨p.α,p.δ-1/2,p.γ,p.β+1/2⟩

def X (r : Row) (x : ℂ) : ℂ :=
  match r with
  | .iii | .v => x
  | .swap => 1-x
  | .recip => x⁻¹
  | .moving => x/(x-1)

def Y (r : Row) (x y : ℂ) : ℂ :=
  match r with
  | .swap => 1-y
  | .moving => (x-y)/(x-1)
  | _ => y⁻¹

def sphere (r : Row) (x : ℂ) : Option ℂ → Option ℂ :=
  match r with
  | .swap | .moving => Option.map (Y r x)
  | _ => fun u => match u with
    | none => some 0
    | some y => if y = 0 then none else some y⁻¹

/-- Solve y(X ξ) = Y(ξ,η(ξ)) for η. -/
def pull (r : Row) (y : ℂ → ℂ) (x : ℂ) : ℂ :=
  match r with
  | .moving => x-(x-1)*y (X r x)
  | .swap => 1-y (X r x)
  | _ => (y (X r x))⁻¹

def Spec.geometry : Prop :=
  ∀ (r : Row) (x : ℂ), x ∈ base (eqn r) →
    X r x ∈ base (eqn r) ∧ AnalyticAt ℂ (X r) x ∧ X r (X r x) = x ∧
    sphere r x '' exceptional (eqn r) x = exceptional (eqn r) (X r x) ∧
    (∀ u, sphere r (X r x) (sphere r x u) = u) ∧
    (∀ y, ordinary (eqn r) x y →
      sphere r x (some y) = some (Y r x y) ∧ ordinary (eqn r) (X r x) (Y r x y))

def Spec.germs : Prop :=
  ∀ (r : Row) (p : Parameters) (a : ℂ) (y : ℂ → ℂ),
    RegularAt (eqn r) p (X r a) y → a ∈ base (eqn r) →
    RegularAt (eqn r) (params r p) a (pull r y) ∧
    (∀ᶠ x in 𝓝 a, y (X r x) = Y r x (pull r y x)) ∧
    pull r (pull r y) =ᶠ[𝓝 (X r a)] y ∧ params r (params r p) = p

end JointExpansions.AN14.Painleve.Transfer
