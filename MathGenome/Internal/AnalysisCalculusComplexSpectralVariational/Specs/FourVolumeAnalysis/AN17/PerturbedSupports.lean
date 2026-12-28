import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.FenchelMax
import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Ch04.PerturbationAlgebra

open Topology
open VariationalNotes.Ch04.Specs (marginalFunction)
universe u v
namespace FourVolumeAnalysis.AN17.Specs

/-- The marginal in AN17 2.4, its finite neighborhood and the two
characterizations of dual optimality. -/
def perturbedSupports : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) (f : X → WithTop ℝ) (g : Y → WithTop ℝ),
    Proper f → IsConvex f → Proper g → IsConvex g →
    ∀ x₀ ∈ effectiveDomain f, A x₀ ∈ effectiveDomain g → ContinuousAt g (A x₀) →
    ∀ p : ℝ, (⨅ x, toEReal (f x + g (A x))) = (p : EReal) →
    let Φ : X × Y → WithTop ℝ := fun z => f z.1 + g (A z.1 + z.2)
    let D := fun q : Y →L[ℝ] ℝ => -conjugate f (-(q.comp A)) - conjugate g q
    Proper Φ ∧ IsConvex Φ ∧ marginal Φ 0 = (p : EReal) ∧
    (∃ r M : ℝ, 0 < r ∧ ∀ y : Y, ‖y‖ < r → marginal Φ y ≤ (M : EReal)) ∧
    (∀ y, marginal Φ y ≠ ⊥) ∧
    (∀ y, toEReal (marginalFunction Φ y) = marginal Φ y) ∧
    marginalFunction Φ 0 = (p : WithTop ℝ) ∧
    Proper (marginalFunction Φ) ∧ IsConvex (marginalFunction Φ) ∧
    (∃ U : Set Y, U ∈ 𝓝 (0 : Y) ∧ (∀ y ∈ U, marginalFunction Φ y < ⊤) ∧
      ContinuousOn (fun y => (marginalFunction Φ y).untopD 0) U) ∧
    (⨆ q, D q) = (p : EReal) ∧
    ∀ q, (D q = (p : EReal) ↔ q ∈ subdifferential (marginalFunction Φ) 0) ∧
      (D q = (p : EReal) ↔ ∀ y, ((p + q y : ℝ) : EReal) ≤ marginal Φ y)

end FourVolumeAnalysis.AN17.Specs
