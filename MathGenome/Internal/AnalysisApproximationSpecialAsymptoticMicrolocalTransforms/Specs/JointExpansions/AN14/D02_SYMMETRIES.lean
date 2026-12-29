import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.PainleveTransfers
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Filter Topology
namespace JointExpansions.AN14.Painleve

/-- The exceptional values in the old coordinates are the images of zero.
The inverse sphere maps are included in geometry. -/
def Spec.symmetries : Prop :=
  Transfer.Spec.geometry ∧ Transfer.Spec.germs ∧
  (∀ (r : Transfer.Row) (p : Parameters) (a : ℂ) (η : ℂ → ℂ),
    RegularAt (Transfer.eqn r) (Transfer.params r p) a η →
    RegularAt (Transfer.eqn r) p (Transfer.X r a) (Transfer.pull r η) ∧
    ∀ᶠ x in 𝓝 a, Transfer.pull r η (Transfer.X r x) = Transfer.Y r x (η x)) ∧
  (∀ x : ℂ, Transfer.sphere .iii x (some 0) = none ∧
    Transfer.sphere .v x (some 0) = none ∧
    Transfer.sphere .swap x (some 0) = some 1 ∧
    Transfer.sphere .recip x (some 0) = none ∧
    Transfer.sphere .moving x (some 0) = some (Transfer.X .moving x))

/-- Single-valued meromorphic extension of each lifted germ on the
simply connected exponential cover, for every choice of lift. -/
def Spec.integrableCases : Prop :=
  SimplyConnectedSpace ℂ ∧
  IsCoveringMap (fun t : ℂ => (⟨t.exp, t.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∧
  ∀ (q : Equation) (p : Parameters) (a : ℂ) (y : ℂ → ℂ),
    (q = .III ∧ ((p.β = 0 ∧ p.δ = 0) ∨ (p.α = 0 ∧ p.γ = 0)) ∨
     q = .V ∧ p.γ = 0 ∧ p.δ = 0) →
    RegularAt q p a y → ∀ b : ℂ, Complex.exp b = a →
    ∃ f : ℂ → ℂ, Meromorphic f ∧ f =ᶠ[𝓝 b] y ∘ Complex.exp

end JointExpansions.AN14.Painleve
