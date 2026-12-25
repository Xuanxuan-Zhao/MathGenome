import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_07_Frontier

namespace Specs.GEO02.FGLMConversion

open JointGeometry.FGLM JointGeometry.FGLM.Frontier
open Specs.GEO02.FGLMDefs Specs.JointGeometry.Groebner

universe u v

/-- Interpret the finite list of coded relations as polynomials over the coefficient field. -/
noncomputable def basisValue {K : Type u} [Field K] {n D : ℕ}
    {E : JointGeometry.EffectiveField K} (out : WorkState E n D) :
    List (MvPolynomial (Fin n) K) :=
  out.state.relations.map polynomialValue

/-- An output retains a completed execution of the specified FGLM transitions. -/
abbrev CompletedRun {K : Type u} [Field K] {n D : ℕ}
    {E : JointGeometry.EffectiveField K} (order : MonomialOrder.{0,v} (Fin n))
    (data : CodedInput E n D) :=
  { result : WorkState E n D × List (Monomial n) × ℕ //
    Trace (order := order) data (start E n D) result.2.1 result.2.2 result.1 ∧
    result.1.state.frontier = [] }

/-- Correctness for an input expressed in the given quotient coordinates. -/
def CorrectResult {K : Type u} [Field K] {n D : ℕ} {E : JointGeometry.EffectiveField K}
    {order : MonomialOrder.{0,v} (Fin n)} {data : CodedInput E n D}
    (run : CompletedRun order data) : Prop :=
  ∀ (I : Ideal (MvPolynomial (Fin n) K))
    (coordinates : (MvPolynomial (Fin n) K ⧸ I) ≃ₗ[K] Column K D),
    representsQuotientValue (data.interpret order) I coordinates →
    run.1.2.1.length ≤ 1 + n * D ∧
    isReducedGroebnerBasisValue order I (basisValue run.1.1) ∧
    (D = 0 → basisValue run.1.1 = [1])

/-- The supplied unit and variable multiplication matrices use the quotient coordinates
of the old basis. Any compatible coordinate basis suffices, in particular the old
standard monomial basis. Each popped candidate is counted, even if pruned. -/
def conversionSpec : Prop :=
  ∃ C : ℕ, ∃ convert : ∀ {K : Type u} [Field K] {n D : ℕ}
      {E : JointGeometry.EffectiveField K} {order : MonomialOrder.{0,v} (Fin n)},
      OrderComparison order → (data : CodedInput E n D) → CompletedRun order data,
    ∀ {K : Type u} [Field K] {n D : ℕ} {E : JointGeometry.EffectiveField K}
      (order : MonomialOrder.{0,v} (Fin n)) (cmp : OrderComparison order)
      (data : CodedInput E n D),
      let run := convert cmp data
      (0 < n → 0 < D → run.1.2.2 ≤ C * n * D ^ 3) ∧ CorrectResult run

end Specs.GEO02.FGLMConversion
