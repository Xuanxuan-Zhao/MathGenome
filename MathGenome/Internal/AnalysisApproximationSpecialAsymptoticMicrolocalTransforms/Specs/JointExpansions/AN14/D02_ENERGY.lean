import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EnergyTransport

open Filter Set Topology
namespace JointExpansions.AN14.Painleve.EnergyRow

def energyBound (e : EnergyRow) (p : Parameters) (γ : ℝ → ℂ)
    (Y : ℝ → ℂ → ℂ) (s : Set ℝ) : Prop :=
  ∃ M : ℝ, ∀ t ∈ s, ∃ v : ℂ, ‖v‖ ≤ M ∧
    Tendsto (fun z => e.E p z (Y t z) (deriv (Y t) z)) (𝓝[≠] (γ t)) (𝓝 v)

/-- Finite limits at zero or one, and the pole limit for IV. -/
def approaches (v : Option ℂ) (y : ℝ → Option ℂ) (b : ℝ) : Prop :=
  match v with
  | some c => ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] b, ∃ w, y t = some w ∧ ‖w-c‖ < ε
  | none => ∀ R : ℝ, ∀ᶠ t in 𝓝[<] b, ∀ w, y t = some w → R < ‖w‖

def Spec.energyBounds : Prop :=
  ∀ (e : EnergyRow) (p : Parameters) (a b : ℝ) (γ : ℝ → ℂ) (Y : ℝ → ℂ → ℂ)
    (K : Set ℂ), a < b → IsCompact K → (∀ x ∈ K, e.admissibleBase x) →
    MapsTo γ (Ico a b) K → BoundedVariationOn γ (Ico a b) →
    GermChain (fun f x => MeromorphicSolutionAt e.equation p x f) (Ico a b) γ Y →
    let y := fun t => sphericalValue (Y t) (γ t)
    match e.reference with
    | some c => (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ico a b, ∀ w, y t = some w → ε ≤ ‖w-c‖) →
        e.energyBound p γ Y (Ico a b)
    | none => approaches (match e with | .IVInf => none | .V₁ => some 1 | _ => some 0) y b →
        ∃ d ∈ Ico a b, e.energyBound p γ Y (Ico d b)

end JointExpansions.AN14.Painleve.EnergyRow
