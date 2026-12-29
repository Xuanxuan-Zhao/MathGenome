import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Ch04.ValueSensitivity

open Topology VariationalNotes.Ch04.Specs VariationalNotes.ConvexAnalysis.Specs

universe u v

/-- R057-P1-06-132. The marginal may equal positive infinity away from zero.
Only the algebraic and topological structure needed to form the dual is used on X. -/
def NotesR057.P106.U132.Specs.localValueSensitivity : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : X × Y → WithTop ℝ), IsConvex Φ →
    ∀ p : ℝ, (∀ z, marginal Φ z ≠ ⊥) → marginal Φ 0 = (p : EReal) →
    ∀ (f : Y → ℝ) (D : Y →L[ℝ] ℝ),
    (∀ᶠ z in 𝓝 (0 : Y), marginal Φ z = (f z : EReal)) →
    HasFDerivAt f D 0 →
    subdifferential (marginalFunction Φ) 0 = {D} ∧
    (∀ z, ((p + D z : ℝ) : EReal) ≤ marginal Φ z) ∧
    perturbationDualObjective Φ D = (p : EReal) ∧
    perturbationDualValue Φ = (p : EReal) ∧
    ∀ y : Y →L[ℝ] ℝ, perturbationDualObjective Φ y = (p : EReal) ↔ y = D
